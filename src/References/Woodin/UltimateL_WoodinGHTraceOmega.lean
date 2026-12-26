import UltimateL_WoodinGHTraceScaleJoin
import UltimateL_WoodinSameRealsSequences
import UltimateL_WoodinGHRelativeDC

/-! Closure under ground-model sequences in a full same-real submodel.
For the powerset of the reals this uses the UB trace, not just equality
of reals. The table recovered below has the actual entries upstairs. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Pmax
open UltimateL.Sealing LargeCardinal Internal UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded
variable {N M : Structure.{0}} (W : N.Models ZF) (C : M.Models ZFC) (e : FullMap N M)
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R X Y B : N.Domain}

def GhOmegaClosed (w X : N.Domain) : Prop :=
  ∀ F, Fn0_d (e.map w) (e.map X) F →
    ∃ f, Fn0_d w X f ∧ ∀ i a, Rd_entry_d i a f → Rd_entry_d (e.map i) (e.map a) F

include W C in
theorem gh_omega_closed_reals (real : Baire_d I w R)
    (upper : Baire_d J (e.map w) (e.map R)) : GhOmegaClosed e w R := by
  intro F ff
  obtain ⟨g,gf,rfl⟩ := real_sequence_image_of_same_reals W Z e real upper ff
  exact ⟨g,gf,fun i a ia => (image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 i a g).mp ia⟩

include W C in
theorem gh_omega_closed_naturals (real : Baire_d I w R)
    (upper : Baire_d J (e.map w) (e.map R)) : GhOmegaClosed e w w := by
  intro F ff
  obtain ⟨f,fr,rfl⟩ := (e.full R F).mp ((upper.2 F).mpr (fn0_function_l K ff))
  exact ⟨f,fn0_of_function_l k ((real.2 f).mp fr),
    fun i a ia => (image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 i a f).mp ia⟩

set_predicate GhDecodedUBRow / ghDecodedUBRow_m (w R D i A) in N using W :=
  ⟪∀ x, x ∈ A ↔ x ∈ R ∧ ∃ c ∈ R, ∃ z ∈ R,
    (∀ n ∈ w, rd_entry0_sat_l(n,i,c)) ∧ GhSplit(w,z,c,x) ∧ z ∈ D⟫

set_option maxHeartbeats 1200000 in
theorem gh_omega_closed_real_sets (real : Baire_d I w R)
    (upper : Baire_d J (e.map w) (e.map R))
    (trace : ∀ A, M.MemberSubset A (e.map R) →
      (UniversalBaire (M:=M) (e.map w) (e.map R) A ↔ ∃ a, e.map a = A))
    (pow : N.IsPowerSetOf X R) : GhOmegaClosed e w X := by
  intro F ff
  have ub i A (ia : Rd_entry_d i A F) :
      M.MemberSubset A (e.map R) ∧ UniversalBaire (M:=M) (e.map w) (e.map R) A := by
    obtain ⟨a,ax,rfl⟩ := (e.full X A).mp (ff.bound_l ia).2
    have ar := (image_subset_iff_l e.map e.inj e.full).mpr ((pow a).mp ax)
    exact ⟨ar,(trace _ ar).mpr ⟨a,rfl⟩⟩
  obtain ⟨D,read⟩ := gh_trace_join_ub_rows W C e real upper trace ff ub
  have decode i (iw : N.mem i w) a (ax : N.mem a X) (ia : Rd_entry_d (e.map i) (e.map a) F) :
      GhDecodedUBRow W w R D i a := by
    intro x
    constructor
    · intro xa
      have xr := (pow a).mp ax x xa
      obtain ⟨c,cf,cc⟩ := ZF.exists_constantFunction W I (source:=w) iw
      have cr := (real.2 c).mpr cf
      obtain ⟨z,zr,split⟩ := gh_split_pair W real cr xr
      have all n (nw : N.mem n w) := (cc n i).mpr ⟨nw,rfl⟩
      exact ⟨xr,c,cr,z,zr,all,split,(read i _ c x z ia cr xr zr all split).mpr (e.mem.mpr xa)⟩
    · rintro ⟨xr,c,cr,z,zr,all,split,zd⟩
      exact e.mem.mp ((read i _ c x z ia cr xr zr all split).mp zd)
  obtainₛ f,fn,rf := ⟪i ∈ w ↦ a ∈ X | GhDecodedUBRow(w,R,D,i,a)⟫ using I
  case total =>
    intro i iw
    obtain ⟨a',ax',ia⟩ := ff.2.1 (e.map i) (e.mem.mpr iw)
    obtain ⟨a,ax,rfl⟩ := (e.full X a').mp ax'
    exact ⟨a,decode i iw a ax ia⟩
  case unique =>
    intro i _ a b ha hb
    exact W.1.eq_of_same_members _ _ fun x => (ha x).trans (hb x).symm
  case bound =>
    intro i a _ ha
    exact (pow a).mpr (fun x xa => ((ha x).mp xa).1)
  refine ⟨f,fn0_of_function_l k fn,?_⟩
  intro i a ia
  obtain ⟨iw,ha⟩ := (rf i a).mp ia
  obtain ⟨b',bx',ib⟩ := ff.2.1 (e.map i) (e.mem.mpr iw)
  obtain ⟨b,bx,rfl⟩ := (e.full X b').mp bx'
  have hb := decode i iw b bx ib
  obtain rfl := W.1.eq_of_same_members a b fun x => (ha x).trans (hb x).symm
  exact ib

include W C in
theorem gh_omega_closed_sub (sub : N.MemberSubset X Y) (closed : GhOmegaClosed e w Y) :
    GhOmegaClosed e w X := by
  intro F ff
  have up := (image_subset_iff_l e.map e.inj e.full).mpr sub
  obtain ⟨g,gf,read⟩ := closed F (fn0_of_function_l K
    ((fn0_function_l K ff).mono_target_l J up))
  have bound i a (ia : Rd_entry_d i a g) : N.mem a X := e.mem.mp (ff.bound_l (read i a ia)).2
  refine ⟨g,⟨?_,?_,fun i _ a _ b _ => (fn0_function_l k gf).1.2 i a b⟩,read⟩
  · intro p pg
    obtain ⟨i,iw,a,_,pr⟩ := gf.1 p pg
    exact ⟨i,iw,a,bound i a ⟨p,pr,pg⟩,pr⟩
  · intro i iw
    obtain ⟨a,_,ia⟩ := gf.2.1 i iw
    exact ⟨a,bound i a ia,ia⟩

include W C in
theorem gh_omega_closed_surjection {f : N.Domain} (closed : GhOmegaClosed e w X)
    (fn : N.IsSetFunctionFromTo I f X Y) (onto : N.IsSetSurjectiveOnto I f X Y) :
    GhOmegaClosed e w Y := by
  intro F ff
  let X' := e.map X
  let w' := e.map w
  let f' := e.map f
  have im := image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1
  obtainₛ Q,prod := ⟪w' × X'⟫ using J
  obtainₛ S,law := ⟪p ∈ Q | ∃ i x y, kpair0_sat_l(p,i,x) ∧
    rd_entry0_sat_l(i,y,F) ∧ rd_entry0_sat_l(x,y,f')⟫
  have total i (iw : M.mem i w') : ∃ x, M.mem x X' ∧ Rd_entry_d i x S := by
    obtain ⟨y',yr,iy⟩ := ff.2.1 i iw
    obtain ⟨y,yy,rfl⟩ := (e.full Y y').mp yr
    obtain ⟨x,xx,xy⟩ := onto y yy
    obtain ⟨p,pr⟩ := J.total i (e.map x)
    have xx' := e.mem.mpr xx
    exact ⟨_,xx',p,pr,(law p).mpr ⟨(prod p).mpr ⟨i,iw,_,xx',pr⟩,
      i,_,_,pr,iy,(im x y f).mp xy⟩⟩
  obtain ⟨G,fg,pass⟩ := ZFC.uniformize_l J C total
  obtain ⟨g,gf,read⟩ := closed G (fn0_of_function_l K fg)
  obtainₛ b,bf,graph := ⟪f ∘ g⟫ via (fn0_function_l k gf), fn
  refine ⟨b,fn0_of_function_l k bf,?_⟩
  intro i y iy
  obtain ⟨_,x,ix,xy⟩ := (graph i y).mp iy
  obtain ⟨p,pr,ps⟩ := pass _ _ (read i x ix)
  obtain ⟨_,_,_,v,pr',iv,xv⟩ := (law p).mp ps
  obtain ⟨rfl,rfl⟩ := J.injective pr pr'
  have ifn := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full fn
  exact ifn.1.2 _ _ _ xv ((im x y f).mp xy) ▸ iv

#print axioms gh_omega_closed_real_sets
#print axioms gh_omega_closed_surjection
end UltimateL.Intro.RankMarker
