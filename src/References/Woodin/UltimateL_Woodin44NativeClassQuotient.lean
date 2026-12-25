import UltimateL_Intro_Wellorder
import UltimateL_WoodinRelativeLabelPartition
import YesMetaZFC.Model.SetTheory.Internal.Quotient
import YesMetaZFC.Model.SetTheory.TransitiveImage
import YesMetaZFC.SetTheory.Ord.OrderType

/-! Item ②-3, native quotient and strict alphabet bound.
The exact Woodin dichotomy is an explicit theorem input, not a
postulated ordinal assignment or an upper bound. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal
open UltimateL.Intro UltimateL.Sealing
variable {D N : Structure.{0}} (Z : D.Models ZF) (W : N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "k" => ZF.modelsKP W
local_alias "J" => kp_pair_l K
local_alias "I" => kp_pair_l k

include Z W in
/-- The standard coded quotient commutes with the full inclusion on
the *one and same* universe of real names. No external equivalence
classes or external choice of their representatives occur. -/
theorem gh_native_profile_quotient_image (e : FullMap N D) {R Q q C : N.Domain}
    (h : Qt_map_d R Q q C) :
    Qt_map_d (e.map R) (e.map Q) (e.map q) (e.map C) := by
  let read := image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1
  have fn : Fn0_d (e.map R) (e.map C) (e.map q) :=
    (rq_fn_image_l W Z e.map e.inj e.full R C q).mp h.function
  have up (x c : N.Domain) (xc : Rd_entry_d x c q) :
      Qt_class_d (e.map R) (e.map Q) (e.map x) (e.map c) := by
    have xr := ((h.classes x c).mp xc).2
    intro y
    constructor
    · intro yc
      obtain ⟨z,zc,rfl⟩ := (e.full c y).mp yc
      obtain ⟨zr,xz⟩ := (xr z).mp zc
      exact ⟨e.mem.mpr zr,(read x z Q).mp xz⟩
    · rintro ⟨yr,xy⟩
      obtain ⟨z,zr,rfl⟩ := (e.full R y).mp yr
      exact e.mem.mpr ((xr z).mpr ⟨zr,(read x z Q).mpr xy⟩)
  refine ⟨fn,?_ ,?_⟩
  · intro b
    constructor
    · intro bC
      obtain ⟨c,cC,rfl⟩ := (e.full C b).mp bC
      obtain ⟨x,xc⟩ := (h.range c).mp cC
      exact ⟨e.map x,(read x c q).mp xc⟩
    · rintro ⟨x,xb⟩
      exact (fn.bound_l xb).2
  · intro x b
    constructor
    · intro xb
      obtain ⟨a,ar,rfl⟩ := (e.full R x).mp (fn.bound_l xb).1
      obtain ⟨c,_,rfl⟩ := (e.full C b).mp (fn.bound_l xb).2
      exact ⟨e.mem.mpr ar,up a c ((read a c q).mpr xb)⟩
    · rintro ⟨xr,cb⟩
      obtain ⟨a,ar,rfl⟩ := (e.full R x).mp xr
      obtain ⟨c,_,ac⟩ := h.function.2.1 a ar
      have eq : b=e.map c := Z.1.eq_of_same_members _ _ fun y => (cb y).trans ((up a c ac) y).symm
      exact eq.symm ▸ (read a c q).mp ac

include Z in
/-- The two canonical constructions use literally the same class set. -/
theorem gh_profile_quotient_same_classes {R Q q q' C C' : D.Domain}
    (h : Qt_map_d R Q q C) (h' : Qt_map_d R Q q' C') : C=C' := by
  apply Z.1.eq_of_same_members
  intro c
  constructor
  · intro cc
    obtain ⟨r,rq⟩ := (h.range c).mp cc
    exact (h'.range c).mpr ⟨r,(h'.classes r c).mpr ((h.classes r c).mp rq)⟩
  · intro cc
    obtain ⟨r,rq⟩ := (h'.range c).mp cc
    exact (h.range c).mpr ⟨r,(h.classes r c).mpr ((h'.classes r c).mp rq)⟩

/-- A native injection into a set carrying a native wellordering
pulls that order back to the entire domain, not just each fibre. -/
theorem gh_profile_pull_wellorder {R C O f : D.Domain}
    (inj : D.IsSetInjectionFromTo J f R C) (wo : D.IsSetCodedWellOrder J O C) :
    ∃ U, D.IsSetCodedWellOrder J U R := by
  obtainₛ U,rel,read := ⟪x, y ∈ R | ∃ a ∈ C, ∃ b ∈ C,
    rd_entry0_sat_l(x,a,f) ∧ rd_entry0_sat_l(y,b,f) ∧ rd_entry0_sat_l(a,b,O)⟫ using J
  refine ⟨U,⟨rel.1,⟨?_,?_⟩⟩,?_⟩
  · constructor
    · intro x xr xx
      obtain ⟨_,_,a,ac,b,_,xa,xb,ab⟩ := (read x x).mp xx
      have e := inj.1.1.2 x a b xa xb
      exact wo.linear.2.1.1 a ac (e.symm ▸ ab)
    · intro x xr y yr z zr xy yz
      obtain ⟨_,_,a,ac,b,bc,xa,yb,ab⟩ := (read x y).mp xy
      obtain ⟨_,_,b',_,c,cc,yb',zc,bc'⟩ := (read y z).mp yz
      obtain rfl := inj.1.1.2 y b b' yb yb'
      exact (read x z).mpr ⟨xr,zr,a,ac,c,cc,xa,zc,wo.linear.2.1.2 a ac b bc c cc ab bc'⟩
  · intro x xr y yr
    obtain ⟨a,ac,xa⟩ := inj.1.2.2 x xr
    obtain ⟨b,bc,yb⟩ := inj.1.2.2 y yr
    rcases wo.compare ac bc with eq|ab|ba
    · exact .inl ((inj.2 x y a xa ((Z.1.eq_of_same_members a b eq).symm ▸ yb)) ▸ fun _ => Iff.rfl)
    · exact .inr (.inl ((read x y).mpr ⟨xr,yr,a,ac,b,bc,xa,yb,ab⟩))
    · exact .inr (.inr ((read y x).mpr ⟨yr,xr,b,bc,a,ac,yb,xa,ba⟩))
  · intro A sub ne
    obtainₛ B, bb := ⟪a ∈ C | ∃ x ∈ A, rd_entry0_sat_l(x,a,f)⟫
    obtain ⟨x,xa⟩ := ne
    obtain ⟨a,ac,fa⟩ := inj.1.2.2 x (sub x xa)
    obtain ⟨b,bB,first⟩ := wo.least B (fun c hc => ((bb c).mp hc).1)
      ⟨a,(bb a).mpr ⟨ac,x,xa,fa⟩⟩
    obtain ⟨bc,y,ya,yb⟩ := (bb b).mp bB
    refine ⟨y,ya,fun u ua => ?_⟩
    obtain ⟨c,cc,uc⟩ := inj.1.2.2 u (sub u ua)
    rcases first c ((bb c).mpr ⟨cc,u,ua,uc⟩) with eq|bc'
    · have e := inj.2 y u b yb ((Z.1.eq_of_same_members b c eq).symm ▸ uc)
      exact .inl (e ▸ fun _ => Iff.rfl)
    · exact .inr ((read y u).mpr ⟨sub y ya,sub u ua,b,bc,c,cc,yb,uc,bc'⟩)

/-- Exactly one fixed instance of Woodin's quotient dichotomy is
needed (Chan--Jackson, Thm. 3.2, ZF + AD+). This is the stated
mathematical source, not a new Lean axiom or a claimed proof of it. -/
def GhProfileQuotientDichotomy (R Q : N.Domain) : Prop :=
  ∀ q C : N.Domain, Qt_map_d R Q q C →
    (∃ O, N.IsSetCodedWellOrder I O C) ∨ N.CardinalLessOrEqual I R C

/-- Eliminate the injection alternative using the very same quotient
in the outer model and non-wellorderability of its same reals. -/
theorem gh_profile_native_quotient_wellorder (e : FullMap N D) {R Q q C : N.Domain}
    (h : Qt_map_d R Q q C)
    (dichotomy : GhProfileQuotientDichotomy W R Q)
    (outer : ∃ q' C' O', Qt_map_d (e.map R) (e.map Q) q' C' ∧ D.IsSetCodedWellOrder J O' C')
    (noRealOrder : ∀ O, ¬ D.IsSetCodedWellOrder J O (e.map R)) :
    ∃ O, N.IsSetCodedWellOrder I O C := by
  rcases dichotomy q C h with yes | ⟨f,inj⟩
  · exact yes
  · obtain ⟨q',C',O',h',wo⟩ := outer
    have same := gh_profile_quotient_same_classes Z (gh_native_profile_quotient_image Z W e h) h'
    have f' := KP.kp_injection_image_l k K e.map e.inj e.full inj
    obtain ⟨U,u⟩ := gh_profile_pull_wellorder Z f' (same.symm ▸ wo)
    exact (noRealOrder U u).elim

/-- No class numbers are supplied. Collapse the actual native
wellordering to its order type and number every real by its class.
The result is one native ordinal surjection, strictly below original
Θ, with precisely the original equivalence relation as its kernel. -/
theorem gh_profile_native_small_class_numbers {R A S θ : D.Domain}
    (seed : Seed (M:=D) A R S) (rel : ThetaAt Z seed θ)
    (Q : (relativeModel Z S).Domain)
    (equiv : Qt_equiv_d (seed.real Z) Q)
    (dichotomy : GhProfileQuotientDichotomy (la_model_zf_l S Z seed.transitive) (seed.real Z) Q)
    (outer : ∃ q C O, Qt_map_d R Q.val q C ∧ D.IsSetCodedWellOrder J O C)
    (noRealOrder : ∀ O, ¬ D.IsSetCodedWellOrder J O R) :
    ∃ β u, D.IsOrdinal β ∧ D.mem β θ ∧ La_d S u ∧ D.IsSetFunctionFromTo J u R β ∧
      D.IsSetSurjectiveOnto J u R β ∧
      ∀ a b i j, Rd_entry_d a i u → Rd_entry_d b j u →
        (i=j ↔ Rd_entry_d a b Q.val) := by
  let L := relativeModel Z S
  let V := la_model_zf_l S Z seed.transitive
  let l := ZF.modelsKP V
  let P := kp_pair_l l
  let e : FullMap L D := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let r := seed.real Z
  obtain ⟨q,C,qMap⟩ := qt_map_exists_l V r Q
  obtain ⟨O,wo⟩ := gh_profile_native_quotient_wellorder Z V e qMap dichotomy outer noRealOrder
  obtain ⟨β,ot,_⟩ := ZF.wellOrderType_existsUnique V P wo
  have βord := ot.isOrdinal V P wo
  obtain ⟨g,gb⟩ := ot.equinumerous V P wo
  obtainₛ u,uf,read := ⟪g ∘ q⟫ via (fn0_function_l l qMap.function), gb.1.1
  have onto : L.IsSetSurjectiveOnto P u r β := by
    intro b bb
    obtain ⟨c,cC,cb⟩ := gb.2 b bb
    obtain ⟨x,xc⟩ := (qMap.range c).mp cC
    exact ⟨x,(qMap.function.bound_l xc).1,(read x b).mpr ⟨(qMap.function.bound_l xc).1,c,xc,cb⟩⟩
  have nativeKernel (a b i j : L.Domain) (ai : Rd_entry_d a i u) (bj : Rd_entry_d b j u) :
      i=j ↔ Rd_entry_d a b Q := by
    obtain ⟨_,c,ac,ci⟩ := (read a i).mp ai
    obtain ⟨_,d,bd,dj⟩ := (read b j).mp bj
    exact (show i=j ↔ c=d from ⟨fun eq => gb.1.2 c d j (eq ▸ ci) dj,
      fun eq => gb.1.1.1.2 d i j (eq ▸ ci) dj⟩).trans (qMap.kernel_l V.1 equiv ac bd)
  have upord := (image_ordinal_kp_iff_l e.map e.inj e.full l K).mp βord
  have upfn := KP.kp_function_from_to_image_l l K e.map e.inj e.full uf
  let entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair l) Z.1
  have uponto : D.IsSetSurjectiveOnto J u.val R β.val := by
    intro i ii
    obtain ⟨n,nn,rfl⟩ := (e.full β i).mp ii
    obtain ⟨x,xr,xn⟩ := onto n nn
    exact ⟨x.val,e.mem.mpr xr,(entry x n u).mp xn⟩
  have upKer (a b i j : D.Domain) (ai : Rd_entry_d a i u.val) (bj : Rd_entry_d b j u.val) :
      i=j ↔ Rd_entry_d a b Q.val := by
    obtain ⟨a',_,rfl⟩ := (e.full r a).mp (upfn.input_mem_of_pairMember ai)
    obtain ⟨b',_,rfl⟩ := (e.full r b).mp (upfn.input_mem_of_pairMember bj)
    obtain ⟨i',_,rfl⟩ := (e.full β i).mp (upfn.output_mem_of_pairMember ai)
    obtain ⟨j',_,rfl⟩ := (e.full β j).mp (upfn.output_mem_of_pairMember bj)
    exact (show i'.val=j'.val ↔ i'=j' from ⟨Subtype.ext,congrArg Subtype.val⟩).trans
      ((nativeKernel a' b' i' j' ((entry a' i' u).mpr ai) ((entry b' j' u).mpr bj)).trans
        (entry a' b' Q))
  have small := (gh_relative_support_from_native_class_numbers Z seed rel upord u.property
    upfn uponto (P:=β.val) (h:=u.val) uponto
    (fun a b p p' i ai bi ap bp' =>
      (upfn.1.2 a i p ai ap).symm.trans (upfn.1.2 b i p' bi bp'))).1
  exact ⟨β.val,u.val,upord,small,u.property,upfn,uponto,upKer⟩

#print axioms gh_native_profile_quotient_image
#print axioms gh_profile_native_quotient_wellorder
#print axioms gh_profile_native_small_class_numbers
/-- In the actual traced D the non-wellorderability input itself is
available from the repository, even without invoking the more
general AD implication here. -/
theorem gh_profile_actual_trace_no_order (C : D.Models ZFC) {w R Γ T : D.Domain}
    (real : Baire_d (pairs C) w R)
    (top : UltimateL.Intro.TopGamma (M:=D) w R Γ)
    (trace : UltimateL.Sealing.Trace (M:=D) R Γ) (seed : Seed (M:=D) Γ R T) :
    let ZD := ZFC.models_zf_l C
    let V := la_model_zf_l T ZD seed.transitive
    ∀ O : (relativeModel ZD T).Domain, ¬
      (relativeModel ZD T).IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP V)) O (seed.real ZD) := by
  intro ZD V O
  obtain ⟨p,hp,tc⟩ := (show Seed (M:=D) Γ R T from seed)
  have rev : Seed (M:=D) R Γ T := ⟨p,fun x => (hp x).trans or_comm,tc⟩
  exact trace_not_wellorder C real top trace rev (r := seed.real ZD) rfl

#print axioms gh_profile_actual_trace_no_order
end UltimateL.Intro.RankMarker
