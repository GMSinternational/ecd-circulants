"""Choose few layer keys that cover all cases (greedy)."""
import pickle
from collections import Counter,defaultdict
K=Counter();left=[]
for i in range(5):
    k,l=pickle.load(open(f'layer_{i}.pkl','rb')); K+=k; left+=l
sz=lambda t:t[0]*t[2][0]*5**t[2][2]
opts=set(K); mem=defaultdict(set)
for b in opts:
    for t in b: mem[t].add(b)
forced={next(iter(b)) for b in opts if len(b)==1}
chosen=set(forced); un={b for b in opts if not b&chosen}
while un:
    t=max(mem,key=lambda t:len(mem[t]&un)/sz(t)**.5); chosen.add(t); un-=mem[t]
ch=sorted(chosen,key=lambda t:(sz(t),t))
print('cases',sum(K.values()),'option sets',len(opts),'forced',len(forced),'chosen',len(ch),'sizes',Counter(sz(t)//50*50 for t in ch)); print(ch[-5:])
print('left',len(left),Counter(n for n,_ in left).most_common(12)); print(left[::400])
pickle.dump((ch,left),open('layer_keys.pkl','wb'))
