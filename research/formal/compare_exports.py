"""Compare two newline-delimited Lean exports, pairing records by line number."""
from collections import Counter
import hashlib
from itertools import zip_longest
import json
from pathlib import Path
import sys

first, second, destination=map(Path,sys.argv[1:])
raw_difference=value_difference=metadata_difference=0
examples=[]
kinds=Counter()
digests=[hashlib.sha256(),hashlib.sha256()]
lines=[0,0]
with first.open("rb") as left, second.open("rb") as right:
    for number,(x,y) in enumerate(zip_longest(left,right,fillvalue=b""),1):
        digests[0].update(x)
        digests[1].update(y)
        lines[0]+=bool(x)
        lines[1]+=bool(y)
        if x==y:
            continue
        raw_difference+=1
        a=json.loads(x) if x else {}
        b=json.loads(y) if y else {}
        if a!=b:
            value_difference+=1
            metadata_difference+=int("meta" in a or "meta" in b)
            kinds["/".join(sorted(a))+" -> "+"/".join(sorted(b))]+=1
        if len(examples)<8:
            col=next((i for i,(u,v) in enumerate(zip(x,y)) if u!=v),min(len(x),len(y)))
            examples.append(dict(line=number,first_different_byte_in_line_zero_based=col,
                json_values_equal=a==b,
                cached_excerpt=x[max(0,col-90):col+120].decode("utf8",errors="replace"),
                full_excerpt=y[max(0,col-90):col+120].decode("utf8",errors="replace")))
output=dict(comparison="Records paired by one-based line number, then raw bytes and decoded JSON values compared.",
    cached_sha256=digests[0].hexdigest(),full_sha256=digests[1].hexdigest(),record_counts=lines,
    differing_raw_lines=raw_difference,differing_decoded_json_records=value_difference,
    differing_metadata_records=metadata_difference,record_kinds_with_changed_json=kinds,first_differences=examples)
destination.write_text(json.dumps(output,indent=1,ensure_ascii=False)+"\n",encoding="utf8")
print(lines,raw_difference,value_difference)
