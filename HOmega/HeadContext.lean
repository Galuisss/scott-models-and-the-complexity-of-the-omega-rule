import HOmega.Head

namespace HOmega

def SameHeadNF (M N : T) : Prop :=
  ∀ {l : List T} {n : T}, (∀ t ∈ l, t.Pure) → NF n →
    Red none (spine M l) n → Red none (spine N l) n

end HOmega
