"""Persistent cluster evidence and deterministic source digests."""
import hashlib
import json


def digest(data):
    return hashlib.sha256(data.encode()).hexdigest()


def write(path, record):
    path.write_text(json.dumps({"schema_version": 1, **record},indent=2,sort_keys=True)+"\n")
