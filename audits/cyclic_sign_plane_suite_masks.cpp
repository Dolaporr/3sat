// Classify the successes on *all* two-bit sign-plane suites.
#define main old_cyclic_main
#include "cyclic_sign_plane_programs.cpp"
#undef main
#include <fstream>

struct Scan {
    std::array<unsigned char,65536> possible{};
    unsigned target=0;
    unsigned long long programs=0;
    void mark(unsigned yes,unsigned no) {
        possible[(yes & target) | (no & (65535u ^ target))]=1;
        possible[(no & target) | (yes & (65535u ^ target))]=1;
    }
    void one_slot() {
        for(int map=0;map<81;map++) for(int address=0;address<5;address++) {
            unsigned yes=0,no=0;
            for(int pair=0;pair<16;pair++) {
                int mem[]={pair%4,pair/4,0,0};
                int value=0,seen=0;
                for(int t=0;t<4;t++) {
                    value=mem[address==4 ? value : address];
                    if(seen>>value&1)break;
                    seen|=1<<value;
                    int code=map;
                    for(int i=0;i<value;i++)code/=3;
                    int decision=code%3;
                    if(decision!=2){
                        (decision?yes:no)|=1u<<pair;break;
                    }
                }
            }
            mark(yes,no);
        }
    }
    void schedule(const Op& first,const Op& second,const Shape& shape) {
        const int k=predicates.size();
        std::array<std::array<unsigned short,32>,32> yes{},no{};
        for(int pair=0;pair<16;pair++){
            int times[2][32];int after[32];
            std::fill_n(times[0],32,never); std::fill_n(times[1],32,never);
            std::fill_n(after,32,-1);
            State st{0,static_cast<unsigned char>(pair)};
            static std::array<unsigned,16384> stamps{};static unsigned epoch=0;
            ++epoch;
            int pc=0,t=0;
            while(t<deadline) {
                unsigned key=unsigned(pc)*4096+st.key();
                if(stamps[key]==epoch)break;
                stamps[key]=epoch;
                int op=shape.code[pc];++t;
                if(op<2)data(op==0?first:second,st);
                else {
                    int suffix=-1;
                    if(shape.post && deadline-t>=4-shape.end){
                        State out=st;
                        for(int j=shape.end;j<3;j++)data(shape.code[j]==0?first:second,out);
                        suffix=out.regs;
                    }
                    Mask bits=truth_at[st.regs];
                    while(bits) {
                        int i=__builtin_ctzll(bits);bits&=bits-1;
                        if(times[op-2][i]==never) {
                            times[op-2][i]=t;
                            if(shape.post)after[i]=suffix;
                        }
                    }
                }
                if(++pc==shape.end)pc=shape.left;
            }
            for(int i=0;i<k;i++)for(int j=0;j<k;j++){
                if(shape.post) {
                    if(after[i]>=0)((truth_at[after[i]]>>j&1)?yes:no)[i][j]|=1u<<pair;
                } else {
                    if(times[0][i]<times[1][j])yes[i][j]|=1u<<pair;
                    if(times[0][i]>times[1][j])no[i][j]|=1u<<pair;
                }
            }
        }
        for(int i=0;i<k;i++)for(int j=0;j<k;j++)mark(yes[i][j],no[i][j]);
        programs+=k*k;
    }
};
int main(int argc,char**argv){
    if(argc!=3)return 2;
    bool extra=std::stoi(argv[1])!=0;
    deadline=never;
    make_predicates();assert(predicates.size()==32);
    Scan s; for(unsigned i=0;i<16;i++) if(!((i%4)&(i/4)) && i/4!=3)s.target|=1u<<i;
    auto tabs=alu_tables();
    if(extra)for(int a=0;a<6;a++)for(int b=0;b<6;b++)for(int op=0;op<4;op++){
        Table v;
        for(int z=0;z<16;z++){
            int x=source(a,z),y=source(b,z);
            v[z]=op<=1?(y?x/y:op==0?0:3):(y?x%y:op==2?0:x);
        }
        tabs.insert(v);
    }
    // Each queried register value goes to a verdict or the next execution of the one load.
    s.one_slot();
    std::vector<Op> ops;
    for(int d=0;d<2;d++){
        for(int a=0;a<6;a++)ops.push_back({Kind::Load,a,0,d});
        for(auto v:tabs)ops.push_back({Kind::Alu,0,0,d,v});
    }
    for(int a=0;a<6;a++)for(int b=0;b<6;b++)ops.push_back({Kind::Store,a,b,0});
    auto schedules=shapes();
    for(int a=0;a<6;a++)
        for(const auto& op:ops)for(const auto& sh:schedules)s.schedule({Kind::Load,a,0,0},op,sh);
    std::ofstream out(argv[2],std::ios::binary);
    if (!out) return 2;
    out.write(reinterpret_cast<const char*>(s.possible.data()),s.possible.size());
    std::cout<<tabs.size()<<" ALU tables "<<s.programs<<" two-branch control assignments\n";
}
