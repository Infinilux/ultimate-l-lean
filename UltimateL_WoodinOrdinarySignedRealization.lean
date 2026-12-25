import UltimateL_WoodinOrdinaryRealization
import UltimateL_WoodinRStarSigns

/-!
# From a bounded absolutely complementing pair to the two ℝ* sections

A single ground name works for the ℝ* of every ordinary generic. For
each bounded-stage ordinal-alphabet tree pair that is complementary in
all internally small forcings, the two standard interpretations give a
unique signed partition of that name's evaluation. Neither the old
truth set nor any universal-Baire assertion in the final model is an
input. This does not construct the trees for a specified decoded set.
-/
namespace UltimateL.Intro.WeakCollapse.ProductLevy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
open OrdinaryMeasures
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ A K P U : M.Domain} {G : M.Domain → Prop}

/-- The supremum is an uncountable cardinal, not assumed regular. -/
theorem Ladder.limit_cardinal (a : Ladder Z w δ A) : M.IsUncountableCardinal I w δ := by
  obtain ⟨i,_,iw⟩ := a.omega.1.1
  obtain ⟨κ,kd,ik⟩ := a.seq.2.2 i iw
  refine ⟨⟨a.height,?_⟩,a.height.transitive κ kd w (a.card i κ ik).2⟩
  intro β bd eq
  obtain ⟨j,μ,jm,bm⟩ := a.cofinal β bd
  obtain ⟨g,gi⟩ := eq.symm Z I
  obtain ⟨f,fi⟩ := ZF.exists_inclusionInjection Z I
    (a.height.transitive.memberSubset (a.seq.output_mem_of_pairMember jm))
  exact ZF.cardinal_not_le_member_l I Z (a.card j μ jm).1 bm
    (ZF.exists_compositionInjection Z I fi gi.1)

variable (hi : Levy Z w δ K P U) (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l (Levy.poset Z hi) Z g
variable {e : FullMap M E} (eg : ∀ z, Gval_d M P U P G z (e.map z))
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=δ) C e

/-- The lower truth set is obtained by internal separation and the
original signs already agree there. To recover complementarity at the
birth stage we split that stage over itself; its literal-name endomap
is identity on the *entire* stage, by name uniqueness. -/
theorem birth_ground_pair (a : Ladder Z w δ A) (s : Stage)
    {Ω Q F T S : s.model.Domain}
    (cart : s.model.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc)))
      Q (s.j.map w) Ω)
    (words : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) (s.j.map w) Q F)
    (tr : Tree_d F T) (op : Tree_d F S)
    (all : SmallComplement (ZFC.models_zf_l s.zfc) (s.j.map δ) (s.j.map w) Q F T S) :
    ∃ R₀ X, s.model.MemberSubset X R₀ ∧
      GroundPair (ZFC.models_zf_l s.zfc) (s.j.map w) R₀ X Ω Q F T S := by
  have card := Ladder.limit_cardinal C a
  obtain ⟨i,names,comp⟩ := complement_between C a.omega card.2 card.1 s s (fun _ h => h) all
  have id (x : s.model.Domain) : i.map x = x := by
    obtain ⟨τ,_,tx⟩ := value_name_l x
    exact qval_unique_l (names.2 x τ tx) tx
  have eq : (fun n : Fin 5 => i.map ([s.j.map w,Q,F,T,S].get n)) =
      (fun n => [s.j.map w,Q,F,T,S].get n) := funext fun n => id _
  rw [eq] at comp
  let W := ZFC.models_zf_l s.zfc
  let J := kp_pair_l (ZF.modelsKP W)
  let b := s.j.map w
  have hw := image_omega_kp_l s.j.map s.j.inj s.j.full Z (ZF.modelsKP W) a.omega
  obtain ⟨R₀,real⟩ := baire_exists_l J W hw
  obtainₛ X,read := ⟪x ∈ R₀ | Tp_projection_d(b,b,Q,F,T,x)⟫ using J
  refine ⟨R₀,X,fun x hx => ((read x).mp hx).1,real,cart,words,tr,op,?_⟩
  intro x fx
  have xr := (real.2 x).mpr (fn0_function_l (ZF.modelsKP W) fx)
  have pos := ((read x).trans (and_iff_right xr)).symm
  have law : Tp_projection_d J b b Q F T x ↔ ¬ Tp_projection_d J b b Q F S x := comp x fx
  exact ⟨pos,⟨fun neg hx => law.mp (pos.mpr hx) neg,fun hx =>
    Classical.byContradiction fun no => hx (pos.mp (law.mpr no))⟩⟩

include hi g eg in
/-- The two endpoint sets are specified uniquely by the stage unions.
The lower truth set, its bound, and the exact answers on old reals are
produced along with them. -/
theorem realize_bounded_pair (a : Ladder Z w δ A)
    {R : E.Domain} (star : ∀ x, E.mem x R ↔ StandardRStar Z w δ P U G x) (s : Stage)
    {Ω Q F T S : s.model.Domain} (ord : s.model.IsOrdinal Ω)
    (cart : s.model.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc)))
      Q (s.j.map w) Ω)
    (words : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))) (s.j.map w) Q F)
    (tr : Tree_d F T) (op : Tree_d F S)
    (all : SmallComplement (ZFC.models_zf_l s.zfc) (s.j.map δ) (s.j.map w) Q F T S) :
    ∃ R₀ X, s.model.MemberSubset X R₀ ∧
      GroundPair (ZFC.models_zf_l s.zfc) (s.j.map w) R₀ X Ω Q F T S ∧
      ∃ B D, SignedUnion C s Q F T S R B D ∧
        (∀ y, Fn0_d (s.j.map w) (s.j.map w) y →
          (E.mem (s.i.map y) B ↔ s.model.mem y X) ∧ (E.mem (s.i.map y) D ↔ ¬ s.model.mem y X)) ∧
        ∀ B' D', SignedUnion C s Q F T S R B' D' → B' = B ∧ D' = D := by
  obtain ⟨R₀,X,sub,pair⟩ := birth_ground_pair C a s cart words tr op all
  have card := Ladder.limit_cardinal C a
  obtain ⟨B,D,law,old⟩ := signed_union_exists C hi g eg a.omega card.2 card.1 star s ord pair all
  refine ⟨R₀,X,sub,pair,B,D,law,old,fun B' D' law' => ?_⟩
  exact ⟨ZE.1.eq_of_same_members B' B (fun x => (law'.pos x).trans (law.pos x).symm),
    ZE.1.eq_of_same_members D' D (fun x => (law'.neg x).trans (law.neg x).symm)⟩

#print axioms Ladder.limit_cardinal
#print axioms birth_ground_pair
#print axioms realize_bounded_pair
end UltimateL.Intro.WeakCollapse.ProductLevy
