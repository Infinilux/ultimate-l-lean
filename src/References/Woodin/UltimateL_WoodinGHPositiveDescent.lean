import UltimateL_WoodinGHHomogeneousComplement
import UltimateL_WoodinGHCutMeasure
import UltimateL_WoodinGHRelativeDC
import UltimateL_WoodinGHTraceStrict

/-! # Connecting the positive presentation to the reflected cut

The cut supplies HOD measures above the two requested budgets. These
are used only to bound the budgets, never as ambient ultrafilters.
The three remaining inputs concern the ambient positive presentation,
weak partition cardinals and the height of HOD measurables. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open InnerModel.Relative UltimateL.Intro.WeakCollapse
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
variable {w : H.Domain} {θ P R E : M.Domain}

def GhWeakBelow (ω θ : M.Domain) : Prop :=
  ∀ ν, M.mem ν θ → ∃ κ, M.mem ν κ ∧ M.mem κ θ ∧
    M.IsRegularCardinal J κ ∧ GhWeakPartition Z ω κ

def GhHodBound (w : H.Domain) (θ : M.Domain) : Prop :=
  ∀ δ U : H.Domain, H.IsOrdinal δ → H.mem w δ →
    Maximal_d (ℳ := H) δ U → Ed_nonprincipal_d U → Ed_complete_d δ δ U → ¬ M.mem θ δ.val

def GhPositiveBelow (ω θ E : M.Domain) : Prop :=
  ∃ P Q I G T C F, M.mem P θ ∧ Fseq_space_d J ω ω I ∧ M.IsCartesianProduct J Q ω P ∧
    Fseq_space_d J ω Q G ∧ Tree_d G T ∧ Od_d T ∧ Od_d F ∧ Fn0_d I C F ∧
    (∀ s n U, M.mem n ω → Fn0_d n ω s → Rd_entry_d s U F →
      ∃ X, Rq_words_d n P X ∧ Maximal_d (ℳ := M) X U ∧ Cc_d ω X U) ∧
    StrongPrefixHomogeneity Z ω P Q G T F ∧
    ∀ x, Fn0_d ω ω x → (Tp_projection_d J ω ω Q G T x ↔ M.mem x E)

variable (d : RankCut W) (c : (d.model W).Models ZFC)
    (hw : H.IsOmega w) (pc : Wd_proper_d (pairs c)) (ot : M.IsOrdinal θ)
    (bound : GhHodBound Z w θ)

include c hw pc ot bound in
theorem gh_cut_below_theta : M.MemberSubset d.α.val θ := by
  let e := ghHodIncl Z
  have ord (x : H.Domain) := KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full (a := x)
  have ha := (ord d.α).mp (v_ordinal_l (kp_pair_l (ZF.modelsKP W)) d.rank)
  intro y ya
  have oy := ha.mem ya
  let a : H.Domain := ⟨y,hod_ordinal_l Z oy⟩
  have oa := (ord a).mpr oy
  obtain ⟨δ,U,od,_,wd,ad,_,_,ultra,np,cc⟩ := gh_nonprincipal_above W d c hw pc oa oa ya ya
  rcases KP.ordinal_trichotomy_l K ((ord δ).mp od) ot with eq | dt | td
  · exact eq ▸ (show M.mem y δ.val from ad)
  · exact ot.transitive δ.val dt y ad
  · exact (bound δ U od wd ultra np cc td).elim

include c hw pc ot bound in
theorem gh_negative_of_positive (dc : Dc_d J w.val) (native : M.IsOmega w.val)
    (weak : GhWeakBelow Z w.val θ) (positive : GhPositiveBelow Z w.val θ E) :
    GhNegativeSystems Z d w (fun x => M.mem x E) := by
  obtain ⟨P,Q,I,G,T,C,F,pt,index,pair,space,tree,od,of',tab,rows,hom,test⟩ := positive
  have sub := gh_cut_below_theta Z d c hw pc ot bound
  apply gh_homogeneous_systems Z native dc (ot.mem pt) index pair space tree od of' tab rows hom test d
  intro τ μ ht hm ta ma
  obtain ⟨δ,_,_,da,wd,td,md,_⟩ := gh_nonprincipal_above W d c hw pc ht hm ta ma
  have dt : M.mem δ.val θ := sub δ.val da
  have common : ∃ κ, M.mem P κ ∧ M.mem δ.val κ ∧ M.IsRegularCardinal J κ ∧
      GhWeakPartition Z w.val κ := by
    rcases KP.ordinal_trichotomy_l K (ot.mem pt) (ot.mem dt) with eq | pd | dp
    · obtain ⟨κ,dk,_,reg,h⟩ := weak δ.val dt
      exact ⟨κ,eq.symm ▸ dk,dk,reg,h⟩
    · obtain ⟨κ,dk,_,reg,h⟩ := weak δ.val dt
      exact ⟨κ,reg.isCardinal.1.transitive δ.val dk P pd,dk,reg,h⟩
    · obtain ⟨κ,pk,_,reg,h⟩ := weak P pt
      exact ⟨κ,pk,reg.isCardinal.1.transitive P pk δ.val dp,reg,h⟩
  obtain ⟨κ,pk,dk,reg,h⟩ := common
  have ok := reg.isCardinal.1
  let k : H.Domain := ⟨κ,hod_ordinal_l Z ok⟩
  let e := ghHodIncl Z
  exact ⟨k,(KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full (a := k)).mpr ok,
    ok.transitive δ.val dk w.val wd,ok.transitive δ.val dk τ.val td,ok.transitive δ.val dk μ.val md,
    pk,reg,h⟩

/-- These are separate descriptive and height questions. In particular
the positive system is independent of the rank cut and uses only
countable completeness. -/
def GhLowPositive : Prop := GhForRelative fun Z R =>
  ∀ w r f g x, GhCodeProblem Z R w r f g x →
    ∀ E P, GhLowSolution Z R w f g x E P → GhMarked Z w.val R f.val g.val P →
    ∀ θ, Theta (kp_pair_l (ZF.modelsKP Z)) R θ → GhPositiveBelow Z w.val θ E

def GhRelativeWeak : Prop := GhForRelative fun Z R =>
  ∀ ω θ, Baire_d (kp_pair_l (ZF.modelsKP Z)) ω R →
    Theta (kp_pair_l (ZF.modelsKP Z)) R θ → GhWeakBelow Z ω θ

def GhRelativeHeight : Prop := GhForRelative fun Z R =>
  ∀ w θ, Baire_d (kp_pair_l (ZF.modelsKP Z)) w.val R →
    Theta (kp_pair_l (ZF.modelsKP Z)) R θ → GhHodBound Z w θ

theorem gh_code_systems_of_positive (pos : GhLowPositive) (weak : GhRelativeWeak)
    (height : GhRelativeHeight) : GhCodeSystems := by
  intro V C count wd ω R A S real sub ub t D w r f g x problem E P low mark
  dsimp only
  intro d k ult _ _
  let B := la_model_zf_l S D t.transitive
  obtain ⟨θ,th⟩ := theta_exists B (t.real D)
  exact gh_negative_of_positive B d k problem.2.1.1 ult.woodins th.1
    (height V C count wd real sub ub t w θ problem.1 th)
    (gh_relative_dc C real sub t _ problem.1.1) problem.1.1
    (weak V C count wd real sub ub t _ θ problem.1 th)
    (pos V C count wd real sub ub t w r f g x problem E P low mark θ th)

theorem gh_separation_of_positive (basis : GhFiniteBasis) (pos : GhLowPositive)
    (weak : GhRelativeWeak) (height : GhRelativeHeight) :
    Derives ultimateZFC (negative traceSentence) :=
  gh_trace_separation basis (gh_code_systems_of_positive pos weak height)

#print axioms gh_cut_below_theta
#print axioms gh_negative_of_positive
#print axioms gh_code_systems_of_positive
#print axioms gh_separation_of_positive
end UltimateL.Intro.RankMarker
