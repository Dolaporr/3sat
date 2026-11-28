"""Replay bounded reference debits/credits via offline SPL Token transfers."""
import json, struct
from solders.account import Account
from solders.keypair import Keypair
from solders.pubkey import Pubkey
from solders.instruction import Instruction, AccountMeta
from solders.litesvm import LiteSVM
from solders.transaction import Transaction
from solders.transaction_metadata import TransactionMetadata
from verify import replay

token = Pubkey.from_string("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA")

def run(state):
    vm = LiteSVM().with_default_programs()
    signer = Keypair.from_seed(bytes([1])*32)
    mint = Pubkey.from_bytes(bytes([2])*32)
    addresses = [Pubkey.from_bytes(bytes([i])*32) for i in (3,4,5)]
    assert isinstance(vm.airdrop(signer.pubkey(),10_000_000),TransactionMetadata)
    for addr,balance in zip(addresses,state[:3]):
        data = bytearray(165)
        data[:32] = bytes(mint)
        data[32:64] = bytes(signer.pubkey())
        struct.pack_into('<Q', data, 64, balance)
        data[108] = 1  # initialized token account
        vm.set_account(addr,Account(2_039_280, bytes(data), token))
    expected,_ = replay(state,"reference")
    payer, receiver, _, q, rate = state
    due = q*rate//4
    accepted = payer >= due and receiver + due <= 15
    if accepted:
        metas = [AccountMeta(a,False,True) for a in addresses[:2]]
        metas.append(AccountMeta(signer.pubkey(),True,False))
        ix = Instruction(token,b'\x03'+struct.pack('<Q',due),metas)
        tx = Transaction.new_signed_with_payer([ix],signer.pubkey(),[signer],vm.latest_blockhash())
        outcome = vm.send_transaction(tx)
        assert isinstance(outcome,TransactionMetadata),outcome
    after = tuple(struct.unpack_from('<Q',vm.get_account(a).data,64)[0] for a in addresses)
    assert after == expected
    return dict(state=state,hostAccepted=accepted,splTransferExecuted=accepted,after=after)

if __name__ == "__main__":
    print(json.dumps([run(s) for s in [(1,0,0,2,2),(2,0,0,3,3),(2,4,7,3,3),(0,0,1,3,3),(2,15,1,3,3),(0,1,2,0,0)]],indent=2))
