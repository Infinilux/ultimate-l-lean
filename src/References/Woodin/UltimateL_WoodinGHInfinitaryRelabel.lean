import UltimateL_WoodinGHInfinitaryNames

/-! Uniform compression of the retained Boolean graph in the internal
model of ZF. All closures and well-foundedness arguments are internal. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- All four components are bounded. The leaves draw their labels
from the fixed space S of basic tests. -/
structure GhSmallDiagram (ν S X H L B : M.Domain) : Prop where
  nodes : M.MemberSubset X ν
  edges : ∀ t, M.mem t H → ∃ v, M.mem v X ∧ ∃ u, M.mem u X ∧ KPair_d M t v u
  neg : M.MemberSubset L X
  labels : ∀ t, M.mem t B → ∃ u, M.mem u X ∧ ∃ s, M.mem s S ∧ KPair_d M t u s
  wf : Wf_rel_d X H

set_option maxHeartbeats 1800000 in
/-- Pull back the diagram to all names at once. No choices of inverse
images or simultaneous choices of individual subtree codes are used. -/
theorem gh_infinitary_relabel {ν T G N F D S : M.Domain} (wf : Wf_rel_d T G)
    (labels : ∀ a s, M.mem a T → Rd_entry_d a s F → M.mem s S)
    (rangeD : ∀ u a, Rd_entry_d u a D → M.mem u ν ∧ M.mem a T)
    (unique : ∀ u a b, Rd_entry_d u a D → Rd_entry_d u b D → a=b)
    (down : ∀ u a, Rd_entry_d u a D → ∀ b, M.mem b T → Rd_entry_d b a G → ∃ v, Rd_entry_d v b D) :
    ∃ X H L B, GhSmallDiagram (M:=M) ν S X H L B ∧
      (∀ u, M.mem u X ↔ ∃ a, Rd_entry_d u a D) ∧
      ∀ x V W, Bsem_d I T G N F x V → Bsem_d I X H L B x W →
        ∀ u a, Rd_entry_d u a D → (M.mem u W ↔ M.mem a V) := by
  obtainₛ X,cx := ⟪u ∈ ν | ∃ a, rd_entry0_sat_l(u,a,D)⟫
  have xs : M.MemberSubset X ν := fun u ux => ((cx u).mp ux).1
  have dx u : M.mem u X ↔ ∃ a, Rd_entry_d u a D :=
    ⟨fun ux => ((cx u).mp ux).2,fun ⟨a,ua⟩ => (cx u).mpr ⟨(rangeD u a ua).1,a,ua⟩⟩
  obtainₛ H,rel,ch := ⟪v,u ∈ X | ∃ b a, rd_entry0_sat_l(v,b,D) ∧ rd_entry0_sat_l(u,a,D) ∧
    rd_entry0_sat_l(b,a,G)⟫ using I
  have edge {v u b a} (vb : Rd_entry_d v b D) (ua : Rd_entry_d u a D) :
      Rd_entry_d v u H ↔ Rd_entry_d b a G := by
    constructor
    · intro vu
      obtain ⟨_,_,b',a',vb',ua',ba⟩ := (ch v u).mp vu
      obtain rfl := unique v b b' vb vb'
      obtain rfl := unique u a a' ua ua'
      exact ba
    · exact fun ba => (ch v u).mpr ⟨(dx v).mpr ⟨b,vb⟩,(dx u).mpr ⟨a,ua⟩,b,a,vb,ua,ba⟩
  have well : Wf_rel_d X H := by
    intro Y yx ne
    obtainₛ A,ca := ⟪a ∈ T | ∃ u ∈ Y, rd_entry0_sat_l(u,a,D)⟫
    obtain ⟨u,uy⟩ := ne
    obtain ⟨a,ua⟩ := (dx u).mp (yx u uy)
    obtain ⟨b,ab,min⟩ := wf A (fun c h => ((ca c).mp h).1)
      ⟨a,(ca a).mpr ⟨(rangeD u a ua).2,u,uy,ua⟩⟩
    obtain ⟨_,v,vy,vb⟩ := (ca b).mp ab
    refine ⟨v,vy,?_⟩
    intro t ty tv
    obtain ⟨c,tc⟩ := (dx t).mp (yx t ty)
    exact min c ((ca c).mpr ⟨(rangeD t c tc).2,t,ty,tc⟩) ((edge tc vb).mp tv)
  obtainₛ L,cl := ⟪u ∈ X | ∃ a ∈ N, rd_entry0_sat_l(u,a,D)⟫
  obtainₛ P,cp := ⟪X × S⟫ using I
  obtainₛ B,cb := ⟪t ∈ P | ∃ u s a, kpair0_sat_l(t,u,s) ∧ rd_entry0_sat_l(u,a,D) ∧ rd_entry0_sat_l(a,s,F)⟫
  have neg {u a} (ua : Rd_entry_d u a D) : M.mem u L ↔ M.mem a N := by
    refine ⟨?_,fun an => (cl u).mpr ⟨(dx u).mpr ⟨a,ua⟩,a,an,ua⟩⟩
    intro ul
    obtain ⟨_,b,bn,ub⟩ := (cl u).mp ul
    exact (unique u b a ub ua) ▸ bn
  have leaf {u a} (ua : Rd_entry_d u a D) s : Rd_entry_d u s B ↔ Rd_entry_d a s F := by
    constructor
    · rintro ⟨t,pr,tb⟩
      obtain ⟨_,v,s',b,pr',vb,bs⟩ := (cb t).mp tb
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pr pr'
      obtain rfl := unique u a b ua vb
      exact bs
    · intro af
      obtain ⟨t,pr⟩ := I.total u s
      exact ⟨t,pr,(cb t).mpr ⟨(cp t).mpr ⟨u,(dx u).mpr ⟨a,ua⟩,s,labels a s (rangeD u a ua).2 af,pr⟩,
        u,s,a,pr,ua,af⟩⟩
  refine ⟨X,H,L,B,⟨xs,?_,fun u ul => ((cl u).mp ul).1,fun t tb => (cp t).mp ((cb t).mp tb).1,well⟩,dx,?_⟩
  · intro t th
    obtain ⟨v,u,pr⟩ := rel.1 t th
    obtain ⟨vx,ux,_⟩ := (ch v u).mp ⟨t,pr,th⟩
    exact ⟨v,vx,u,ux,pr⟩
  intro x V W ev ew
  obtainₛ Y,cy := ⟪u ∈ X | ∃ a, rd_entry0_sat_l(u,a,D) ∧ ¬ (u ∈ W ↔ a ∈ V)⟫
  intro u a ua
  apply Classical.byContradiction
  intro diff
  obtain ⟨v,vy,min⟩ := well Y (fun t ty => ((cy t).mp ty).1)
    ⟨u,(cy u).mpr ⟨(dx u).mpr ⟨a,ua⟩,a,ua,diff⟩⟩
  obtain ⟨vx,b,vb,bad⟩ := (cy v).mp vy
  have agree {t c} (tc : Rd_entry_d t c D) (tv : Rd_entry_d t v H) : M.mem t W ↔ M.mem c V :=
    Classical.byContradiction fun miss => min t ((cy t).mpr ⟨(dx t).mpr ⟨c,tc⟩,c,tc,miss⟩) tv
  have ex : (∃ t, M.mem t X ∧ Rd_entry_d t v H ∧ M.mem t W) ↔
      ∃ c, M.mem c T ∧ Rd_entry_d c b G ∧ M.mem c V := by
    constructor
    · rintro ⟨t,tx,tv,tw⟩
      obtain ⟨c,tc⟩ := (dx t).mp tx
      exact ⟨c,(rangeD t c tc).2,(edge tc vb).mp tv,(agree tc tv).mp tw⟩
    · rintro ⟨c,ct,bc,cv⟩
      obtain ⟨t,tc⟩ := down v b vb c ct bc
      have tv := (edge tc vb).mpr bc
      exact ⟨t,(dx t).mpr ⟨c,tc⟩,tv,(agree tc tv).mpr cv⟩
  apply bad
  refine (bsem_node_l I ew vx).trans (Iff.trans ?_ (bsem_node_l I ev (rangeD v b vb).2).symm)
  have lit : Blit_d I B x v ↔ Blit_d I F x b :=
    exists_congr fun s => and_congr (leaf vb s) Iff.rfl
  have uni : Buni_d I L B v ↔ Buni_d I N F b :=
    and_congr (not_congr (neg vb)) (not_congr (exists_congr (leaf vb)))
  exact or_congr lit (or_congr (and_congr (neg vb) (not_congr ex)) (and_congr uni ex))

#print axioms gh_infinitary_relabel
end UltimateL.Intro.RankMarker
