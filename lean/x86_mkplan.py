# mkplan.py <kernel>: the 2N-node body plan (as find_plan returns it, restricted to the body window) rebuilt from the
# generated plans/<kernel>_Baf.json and _Bb.json of a run WITHOUT the scalar-node cut rule (those hold every cut of
# the window that passed the first rule and the rounds after each).  Boundary cuts (tW, tC-1) only carry the rounds.
import json, sys
k = sys.argv[1]; src = sys.argv[2]
a = json.load(open(f"{src}/{k}_Baf.json")); b = json.load(open(f"{src}/{k}_Bb.json"))
assert a["end"] == b["entry"] and a["rounds"][-1] == b["rounds"][0]
cuts = a["cuts"] + [a["end"] - 1] + b["cuts"] + [b["end"] - 1]
rounds = a["rounds"][:-1] + b["rounds"]
assert len(rounds) == len(cuts) + 1, (len(rounds), len(cuts))
json.dump({"kernel": k, "count": a["count"], "lanes": a["lanes"], "entry": a["entry"], "end": 10**9, "cuts": cuts, "rounds": rounds}, sys.stdout)
