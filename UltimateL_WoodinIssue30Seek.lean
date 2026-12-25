import UltimateL_WoodinIssue30GroundChoice
/-!
# Issue 30: a closed marked projection test

For a fixed old input h, require slot a to occur. The partial
graph z may prescribe its digits (or be empty); if b is a natural,
also require the strict predecessors of a to match those of b in
the specified presentation T. Setting b = omega disables that
second test. Neither the whole chart nor a chosen ordinal name
is part of a finite state.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


set_predicate Issue30Seek / issue30Seek_m (h a b T z n t s u v) in M using (Extensional M) :=
  ⟪a ∈ n ∧ Issue30Width(n,u) ∧ Issue30Width(n,v) ∧ Issue30Level(n,s) ∧
    ∃ x r A R F y, Issue30Pack(t,x,r,A,R,F) ∧ Issue30Width(n,x) ∧ x ⊆ h ∧
      a ∈ A ∧ entry_sat_l(a,y,F) ∧
      (∀ i j k, entry_sat_l(i,j,y) → entry_sat_l(i,k,z) →
        Formula.satisfies_extensionalEq_iff_eq(j,k)) ∧
      (b ∈ n → Issue30Align(n,a,b,R,T,u,v))⟫

set_predicate Issue30SeekStep / issue30SeekStep_m (h a b T z x y) in M using (Extensional M) :=
  ⟪∃ n t s u v m t' s' u' v',
    Issue30Pack(x,n,t,s,u,v) ∧ Issue30Pack(y,m,t',s',u',v') ∧
    n ∈ m ∧ u ⊆ u' ∧ v ⊆ v' ∧ Issue30Extends(n,t,t') ∧ Issue30Extends(n,s,s') ∧
    Issue30Seek(h,a,b,T,z,n,t,s,u,v)⟫

section
variable {N : Structure.{0}} (ZN : N.Models ZF) (k : FullMap M N)
include Z ZN

theorem issue30_width_pull {n s : M.Domain}
    (h : Issue30Width (M:=N) (k.map n) (k.map s)) :
    Issue30Width (M:=M) n s := by
  intro i
  constructor
  · intro hi
    obtain ⟨b,hb⟩ := (h _).mp (k.mem.mpr hi)
    obtain ⟨j,c,v,eq,_⟩ := image_entry_pull_l (ZF.modelsKP Z) ZN.1 k.map k.inj k.full hb
    exact ⟨c,k.inj eq ▸ v⟩
  · rintro ⟨b,hb⟩
    exact k.mem.mp ((h _).mpr ⟨_,(image_entry_iff_l k.map k.inj k.full
      (KP.exists_pair (ZF.modelsKP Z)) ZN.1 _ _ _).mp hb⟩)

theorem issue30_extends_pull {n t t' : M.Domain}
    (h : Issue30Extends (M:=N) (k.map n) (k.map t) (k.map t')) :
    Issue30Extends (M:=M) n t t' := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p,q,xy,rs,ab,rt,fd⟩ := h
  obtain ⟨x,r,A,R,F,px,rfl,rfl,rfl,rfl,rfl⟩ := issue30_pack_pull Z ZN k p
  obtain ⟨y,s,B,T,D,py,rfl,rfl,rfl,rfl,rfl⟩ := issue30_pack_pull Z ZN k q
  have inc := @image_subset_iff_l M N k.map k.inj k.full
  have edge := image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1
  refine ⟨x,r,A,R,F,y,s,B,T,D,px,py,(@inc _ _).mp xy,(@inc _ _).mp rs,?_,?_,?_⟩
  · exact fun i hi => k.mem.symm.trans ((ab _ (k.mem.mpr hi)).trans k.mem)
  · exact fun i hi j hj => (edge _ _ _).trans
      ((rt _ (k.mem.mpr hi) _ (k.mem.mpr hj)).trans (edge _ _ _).symm)
  · exact fun i hi z y' fz dy => (@inc _ _).mp (fd _ (k.mem.mpr hi) _ _
      ((edge _ _ _).mp fz) ((edge _ _ _).mp dy))

theorem issue30_align_pull {n a b R T u v : M.Domain}
    (h : Issue30Align (M:=N) (k.map n) (k.map a) (k.map b) (k.map R) (k.map T)
      (k.map u) (k.map v)) : Issue30Align (M:=M) n a b R T u v := by
  have edge := image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1
  constructor
  · intro i hi j hj
    exact (and_congr (edge _ _ _) (edge _ _ _)).trans
      ((h.1 _ (k.mem.mpr hi) _ (k.mem.mpr hj)).trans
        (and_congr (edge _ _ _).symm (edge _ _ _).symm))
  · intro i hi j hj l hl r hr ia ij la lr
    exact (edge _ _ _).trans ((h.2 _ (k.mem.mpr hi) _ (k.mem.mpr hj) _ (k.mem.mpr hl)
      _ (k.mem.mpr hr) ((edge _ _ _).mp ia) ((edge _ _ _).mp ij)
      ((edge _ _ _).mp la) ((edge _ _ _).mp lr)).trans (edge _ _ _).symm)



theorem issue30_level_pull {n s : M.Domain}
    (hit : Issue30Level (M:=N) (k.map n) (k.map s)) : Issue30Level (M:=M) n s := by
  obtain ⟨_,_,_,_,_,p,c⟩ := hit
  obtain ⟨x,r,A,R,F,q,rfl,rfl,rfl,rfl,rfl⟩ := issue30_pack_pull Z ZN k p
  exact ⟨x,r,A,R,F,q,issue30_width_pull Z ZN k c⟩

theorem issue30_seek_pull {h a b T z n t s u v : M.Domain}
    (hit : Issue30Seek (M:=N) (k.map h) (k.map a) (k.map b) (k.map T) (k.map z) (k.map n)
      (k.map t) (k.map s) (k.map u) (k.map v)) :
    Issue30Seek (M:=M) h a b T z n t s u v := by
  obtain ⟨an,wu,wv,ns,_,_,_,_,_,_,p,wx,xh,aa,ay,bits,align⟩ := hit
  obtain ⟨x,r,A,R,F,pack,rfl,rfl,rfl,rfl,rfl⟩ := issue30_pack_pull Z ZN k p
  obtain ⟨c,y,cy,hc,rfl⟩ := image_entry_pull_l (ZF.modelsKP Z) ZN.1 k.map k.inj k.full ay
  obtain rfl := k.inj hc
  have edge := image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP Z)) ZN.1
  exact ⟨k.mem.mp an,issue30_width_pull Z ZN k wu,issue30_width_pull Z ZN k wv,
    issue30_level_pull Z ZN k ns,x,r,A,R,F,y,pack,issue30_width_pull Z ZN k wx,
    (image_subset_iff_l k.map k.inj k.full).mp xh,k.mem.mp aa,cy,
    fun i j l ij il => k.inj (bits _ _ _ ((edge _ _ _).mp ij) ((edge _ _ _).mp il)),
    fun bn => issue30_align_pull Z ZN k (align (k.mem.mpr bn))⟩

theorem issue30_seek_step_pull {h a b T z x y : M.Domain}
    (hit : Issue30SeekStep (M:=N) (k.map h) (k.map a) (k.map b) (k.map T) (k.map z)
      (k.map x) (k.map y)) :
    Issue30SeekStep (M:=M) h a b T z x y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p,q,nm,uu,vv,tt,ss,cl⟩ := hit
  obtain ⟨n,t,s,u,v,px,rfl,rfl,rfl,rfl,rfl⟩ := issue30_pack_pull Z ZN k p
  obtain ⟨m,t',s',u',v',py,rfl,rfl,rfl,rfl,rfl⟩ := issue30_pack_pull Z ZN k q
  exact ⟨n,t,s,u,v,m,t',s',u',v',px,py,k.mem.mp nm,
    (image_subset_iff_l k.map k.inj k.full).mp uu,(image_subset_iff_l k.map k.inj k.full).mp vv,
    issue30_extends_pull Z ZN k tt,issue30_extends_pull Z ZN k ss,issue30_seek_pull Z ZN k cl⟩
end

#print axioms issue30_seek_step_pull
end UltimateL.Intro.WeakCollapse
