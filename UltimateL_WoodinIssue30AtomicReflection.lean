import UltimateL_WoodinIssue30CountableRank
/-!
# Issue 30: absolute atomic forcing over an arbitrary full-member map

The upper model might contain new candidate bisimulations of the
old names. We reflect equality by choosing a minimal discrepancy
*in the upper model*, comparing with the image of the lower maximal
bisimulation. Neither model is assumed externally well-founded.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


include Z in
theorem issue30_entry_min {S : M.Domain} (ne : ∃ t, M.mem t S) :
    ∃ t, M.mem t S ∧ ∀ x p, Entry_d M x p t → ¬ M.mem x S := by
  obtainₛ U, un := ⟪⋃S⟫
  obtainₛ V, vn := ⟪⋃U⟫
  obtainₛ D, dn := ⟪U ∪ V⟫
  obtainₛ W, wn := ⟪S ∪ D⟫
  obtainₛ Y, mem := ⟪t ∈ W | t ∈ S ∨
    ∃ s ∈ S, ∃ p ∈ s, ∃ c ∈ p, ∃ x ∈ c, x ∈ S ∧ (t = p ∨ t = c)⟫
  have sub (t) (ts : M.mem t S) : M.mem t Y :=
    (mem t).mpr ⟨(wn t).mpr (.inl ts),.inl ts⟩
  have mid s (ss : M.mem s S) p (ps : M.mem p s) c (cp : M.mem c p)
      x (xc : M.mem x c) (xs : M.mem x S) : M.mem p Y ∧ M.mem c Y := by
    have pu := (un p).mpr ⟨s,ss,ps⟩
    have cv := (vn c).mpr ⟨p,pu,cp⟩
    exact ⟨(mem p).mpr ⟨(wn p).mpr (.inr ((dn p).mpr (.inl pu))),
        .inr ⟨s,ss,p,ps,c,cp,x,xc,xs,.inl rfl⟩⟩,
      (mem c).mpr ⟨(wn c).mpr (.inr ((dn c).mpr (.inr cv))),
        .inr ⟨s,ss,p,ps,c,cp,x,xc,xs,.inr rfl⟩⟩⟩
  obtain ⟨s,ss⟩ := ne
  obtain ⟨t,ty,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨s,sub s ss⟩
  rcases ((mem t).mp ty).2 with ts|⟨a,hs,p,pa,c,cp,x,xc,xs,eq⟩
  · refine ⟨t,ts,?_⟩
    rintro x b ⟨p,⟨_,c,_,pair,outer⟩,pt⟩ xs
    exact least p (mid t ts p pt c ((outer c).mpr (.inr rfl))
      x ((pair x).mpr (.inl rfl)) xs).1 pt
  · rcases eq with rfl|rfl
    · exact (least c (mid _ hs _ pa _ cp _ xc xs).2 cp).elim
    · exact (least x (sub _ xs) xc).elim

variable {N : Structure.{0}} (ZN : N.Models ZF) (k : FullMap M N)
include Z ZN

theorem issue30_relation_pull {p s t F : M.Domain}
    (hit : Rel_d N (k.map F) (k.map p) (k.map s) (k.map t)) :
    Rel_d M F p s t := by
  obtain ⟨q,⟨d,dt,qd⟩,qf⟩ := hit
  obtain ⟨r,rf,rfl⟩ := (k.full _ _).mp qf
  have pull := @image_kpair_pull_l M N (ZF.modelsKP Z) ZN.1 k.map k.inj k.full
  obtain ⟨p',u,rp,eq,rfl⟩ := pull qd
  obtain ⟨s',t',us,eq',eq''⟩ := pull dt
  obtain rfl := k.inj eq
  obtain rfl := k.inj eq'
  obtain rfl := k.inj eq''
  exact ⟨r,⟨u,us,rp⟩,rf⟩

set_option maxHeartbeats 1500000 in
theorem issue30_atomic_iff {P R z p s t : M.Domain} (hs : Name_d M P s) (ht : Name_d M P t) :
    Eq_force_d M P R z p s t ↔
      Eq_force_d N (k.map P) (k.map R) (k.map z) (k.map p) (k.map s) (k.map t) := by
  refine ⟨image_eq_force_l (ZF.modelsKP Z) ZN.1 k.map k.inj k.full,fun eq => ?_⟩
  have kp := ZF.modelsKP Z
  obtain ⟨S,ss,ts,supp⟩ := name_support_l M (KP.exists_pair kp) (KP.exists_union kp) hs ht
  obtain ⟨X,carrier⟩ := triple_carrier_l M kp P S
  obtain ⟨F,maximal⟩ := bisim_max_l M Z P R z X
  apply (eq_force_local_l M kp supp carrier maximal (k.mem.mp eq.1) ss ts).mpr
  apply Classical.byContradiction
  intro fail
  let Q := k.map P
  let T := k.map R
  let b := k.map z
  let C := k.map S
  let E := k.map F
  obtainₛ Y, bad := ⟪u ∈ C | ∃ v ∈ C, ∃ r ∈ Q,
    eq_force_sat_l(Q,T,b,r,u,v) ∧ ¬ rel_sat_l(E,r,u,v)⟫
  have sy := (bad (k.map s)).mpr ⟨k.mem.mpr ss,k.map t,k.mem.mpr ts,k.map p,
    eq.1,eq,fun h => fail (issue30_relation_pull Z ZN k h)⟩
  obtain ⟨x,xy,least⟩ := issue30_entry_min ZN ⟨_,sy⟩
  obtain ⟨xc,y,yc,r,rq,hit,notRel⟩ := (bad x).mp xy
  obtain ⟨u,us,rfl⟩ := (k.full S _).mp xc
  obtain ⟨v,vs,rfl⟩ := (k.full S _).mp yc
  obtain ⟨q,qp,rfl⟩ := (k.full P _).mp rq
  have edge := image_entry_iff_l k.map k.inj k.full (KP.exists_pair kp) ZN.1
  have pull := @image_entry_pull_l M N kp ZN.1 k.map k.inj k.full
  have es := (image_supp_l kp ZN.1 k.map k.inj k.full).mp supp
  have name x (xs : M.mem x S) : Name_d N Q (k.map x) := ⟨C,k.mem.mpr xs,es⟩
  have below {l m} : Below_d M P R z l m ↔ Below_d N Q T b (k.map l) (k.map m) :=
    and_congr k.mem.symm (and_congr (not_congr k.inj.eq_iff.symm) (edge _ _ _))
  have descend {l i j a} (lp : M.mem l P)
      (iu : Entry_d M i a u) (js : M.mem j S)
      (up : Eq_force_d N Q T b (k.map l) (k.map i) (k.map j)) :
      Eq_force_d M P R z l i j := by
    have is' := (supp_entry_l M supp us iu).1
    apply (eq_force_local_l M kp supp carrier maximal lp is' js).mpr
    apply Classical.byContradiction
    intro no
    exact least _ _ ((edge _ _ _).mp iu) ((bad _).mpr ⟨k.mem.mpr is',
      k.map j,k.mem.mpr js,k.map l,k.mem.mpr lp,up,
      fun h => no (issue30_relation_pull Z ZN k h)⟩)
  obtain ⟨_,left,right⟩ := (eq_force_unfold_l N ZN (name _ us) (name _ vs)).mp hit
  have old : Eq_force_d M P R z q u v := by
    apply (eq_force_unfold_l M Z ⟨S,us,supp⟩ ⟨S,vs,supp⟩).mpr
    refine ⟨qp,?_,?_⟩
    · intro i a ia m mq ma
      obtain ⟨l,j,c,lm,jc,lc,up⟩ :=
        left _ _ ((edge _ _ _).mp ia) _ (below.mp mq) ((edge _ _ _).mp ma)
      obtain ⟨l',lp,rfl⟩ := (k.full P _).mp lm.1
      obtain ⟨j',c',jc',rfl,rfl⟩ := pull jc
      exact ⟨l',j',c',below.mpr lm,jc',(edge _ _ _).mpr lc,
        descend lp ia (supp_entry_l M supp vs jc').1 up⟩
    · intro j a ja m mq ma
      obtain ⟨l,i,c,lm,ic,lc,up⟩ :=
        right _ _ ((edge _ _ _).mp ja) _ (below.mp mq) ((edge _ _ _).mp ma)
      obtain ⟨l',lp,rfl⟩ := (k.full P _).mp lm.1
      obtain ⟨i',c',ic',rfl,rfl⟩ := pull ic
      exact ⟨l',i',c',below.mpr lm,ic',(edge _ _ _).mpr lc,
        descend lp ic' (supp_entry_l M supp vs ja).1 up⟩
  obtain ⟨d,⟨a,av,da⟩,df⟩ := (eq_force_local_l M kp supp carrier maximal qp us vs).mp old
  exact notRel ⟨k.map d,⟨k.map a,image_kpair_l k.map k.full av,
    image_kpair_l k.map k.full da⟩,k.mem.mpr df⟩

#print axioms issue30_entry_min
#print axioms issue30_atomic_iff
end UltimateL.Intro.WeakCollapse
