import UltimateL_WoodinActualOrdinaryTail
import UltimateL_WoodinTailDensity
import UltimateL_WoodinWilsonResidualSelection

/-! # A ground product selected for a probe of the given full quotient

The arbitrary probe is taken in M[G], not in a replacement copy. Pull
it across the actual tail isomorphism, select the product before the
tree pair, and return the *forcing assertion*, including new reals, to
M[G]. No post-tail subset closure is used. -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy UltimateL.CaptureModel
open OrdinaryTailProof
open UltimateL.CoveringInternal
universe u v

private theorem checked_complements_pull_iso
    {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (ZN : N.Models ZF)
    (f : M.Domain → N.Domain) (onto : Function.Surjective f)
    (mem : ∀ x y, M.mem x y ↔ N.mem (f x) (f y))
    {P U w Y F T S : M.Domain}
    (h : ForcesChecked (f P) (f U) complement_m (fun i => [f w,f Y,f F,f T,f S].get i)) :
    ForcesChecked P U complement_m (fun i => [w,Y,F,T,S].get i) := by
  let ρ : Env M 7 := ⟨fun i => [P,U,w,Y,F,T,S].get i,fun _ => P⟩
  let η := image_env_l f ρ
  let φ : Formula 1 7 := qComplements_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6)
  have tr : Formula.satisfies η φ := (qComplements_sat_l ZN η
    (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)).mpr
    ((qComplements_iff _ _ _ _ _ _ _).mpr h)
  exact (qComplements_iff P U w Y F T S).mp ((qComplements_sat_l Z ρ
    (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)).mp
    ((formula_image_l f onto mem φ ρ).mpr tr))

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
variable {w α β K₀ P₀ U₀ K P U : M.Domain}
    (lo : Levy Z w α K₀ P₀ U₀) (hi : Levy Z w β K P U)
    {G : M.Domain → Prop} (gen : Generic_d M P U P G)
local_alias "H" => fun p => M.mem p P₀ ∧ G p
local_alias "A" => extension_l M Z P₀ U₀ P₀ H
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l (Levy.poset Z hi) Z gen

variable (h : Generic_d M P₀ U₀ P₀ H) (j : FullMap M A)
    (jg : ∀ x, Gval_d M P₀ U₀ P₀ H x (j.map x))
include lo hi gen h jg in
/-- For any poset of the actual given full ordinary extension, choose a
bounded sequence-collapse product *in its actual prefix* before any tree
witness. If an exact prefix pair covers this single product, its images
force complementary projections in the given poset of the full model. The exact pair can be in a smaller native target: no common reals are required. -/
theorem actual_ordinary_product_for_given_probe (hw : M.IsOmega w)
    (oa : M.IsOrdinal α) (ab : M.MemberSubset α β)
    (high : UnboundedInaccessibles C)
    (count : ∃ en : Nat → M.Domain, Function.Surjective en)
    {V W : E.Domain} (ov : Cond_order_d E V W V) :
    let ZA := preserves_zf_l (Levy.poset Z lo) Z h
    let IA := kp_pair_l (ZF.modelsKP ZA)
    ∃ B S, ∃ _tail : OrdinaryTail K₀ P B S, ∃ i : FullMap A E,
      (∀ x τ, Qval_d M P₀ U₀ P₀ H τ x → Qval_d M P U P G τ (i.map x)) ∧
      ∃ κ μ Q R D L : A.Domain,
        A.IsRegularCardinal IA κ ∧ A.IsStrongLimitCardinal IA κ ∧ A.mem (j.map w) κ ∧
        A.mem μ κ ∧ A.CardinalLessOrEqual IA (j.map B) μ ∧
        Fseq_space_d IA (j.map w) κ Q ∧ Cond_order_d A Q R Q ∧
        (∀ a b, Entry_d A a b R ↔ A.mem a Q ∧ A.mem b Q ∧ A.MemberSubset b a) ∧
        Prod_d ZA (j.map B) (j.map S) Q R D L ∧ Cond_order_d A D L D ∧
        ∀ {Tgt : Structure.{u}} (CT : Tgt.Models ZFC) (r : FullMap Tgt A)
          (wₜ R₀ X Ω Y F T S₀ : Tgt.Domain), r.map wₜ = j.map w →
          GroundPair (ZFC.models_zf_l CT) wₜ R₀ X Ω Y F T S₀ →
          Cr_force_cover_d (M := A) D L (r.map wₜ) (r.map Y) (r.map F) (r.map T) (r.map S₀) →
          ForcesChecked V W complement_m (fun v =>
            [i.map (r.map wₜ),i.map (r.map Y),i.map (r.map F),i.map (r.map T),i.map (r.map S₀)].get v) := by
  obtain ⟨B,S,tail,K',g,_,i,keep,f,fm,_,onto,over⟩ :=
    split_checked_tail C lo hi gen h j jg hw oa ab
  let ZA := preserves_zf_l (Levy.poset Z lo) Z h
  let CA := preserves_zfc_l (Levy.poset Z lo) C h
  let O := image_cond_order_l (ZF.modelsKP Z) ZA.1 j.map j.inj j.full (tail.poset C)
  let N := extension_l A ZA (j.map B) (j.map S) (j.map B) K'
  let ZN := preserves_zf_l O ZA g
  have el : Pe_d f := fun φ _ ρ => formula_image_l f onto fm φ ρ
  have vOrd := em_order_l ZE.1 ZN.1 f el ov
  obtain ⟨t,ht,top⟩ := middle_top C hw hi tail
  have top' x (hx : A.mem x (j.map B)) : Entry_d A x (j.map t) (j.map S) := by
    obtain ⟨y,hy,rfl⟩ := (j.full B x).mp hx
    exact (image_entry_iff_l j.map j.inj j.full (KP.exists_pair (ZF.modelsKP Z)) ZA.1 _ _ _).mp (top y hy)
  obtain ⟨p,gp⟩ := g.inhabited
  have gt := g.upward p (j.map t) gp (j.mem.mpr ht) (top' p (g.proper p gp).1)
  obtain ⟨l,lc,lf,li⟩ := check_map_l O ZA g gt
  let k : FullMap A N := ⟨l,li,lf⟩
  have kg x : Gval_d A (j.map B) (j.map S) (j.map B) K' x (k.map x) :=
    (gval_check_map_l O ZA g gt l lc x (l x)).mpr rfl
  have agree x : f (i.map x) = k.map x := ((over x (i.map x)).mp rfl).unique_l O ZA g (kg x)
  have highA : UnboundedInaccessibles CA := by
    intro a ord
    obtain ⟨e,_,_,κ,_,_,_,_,_,_,_,_,_,_,_,_,ak,_,reg,sl,_,_⟩ :=
      canonical_probe_budget_in_extension C (Levy.poset Z lo) h high hw a ord
    exact ⟨e.map κ,ak,reg,sl⟩
  obtain ⟨en,ens⟩ := count
  have countA := extension_countable_l (B := P₀) (R := U₀) (z := P₀) (G := H) Z en ens
  obtain ⟨κ,μ,Q,R,D,L,reg,sl,wk,mk,sm,vSmall,seq,ord,rels,prod,op,_⟩ :=
    product_test_for_arbitrary_residual_probe CA O top' g gt k kg countA highA
      (image_omega_kp_l j.map j.inj j.full Z (ZF.modelsKP ZA) hw) vOrd
  refine ⟨B,S,tail,i,keep,κ,μ,Q,R,D,L,reg,sl,wk,mk,sm,seq,ord,rels,prod,op,?_⟩
  intro Tgt CT r wₜ R₀ X Ω Y F T S₀ weq pair cover
  have card : A.IsUncountableCardinal (kp_pair_l (ZF.modelsKP ZA)) (r.map wₜ) κ :=
    ⟨reg.isCardinal,weq.symm ▸ wk⟩
  have fs : Fseq_space_d (kp_pair_l (ZF.modelsKP ZA)) (r.map wₜ) κ Q := weq.symm ▸ seq
  have force := wilson_residual_probe_complement_from_inner CA prod O ord op top' g gt k kg
    countA CT r pair card mk sm fs rels cover vOrd vSmall
  apply checked_complements_pull_iso ZE ZN f onto fm
  rw [agree (r.map wₜ),agree (r.map Y),agree (r.map F),agree (r.map T),agree (r.map S₀)]
  exact force

#print axioms actual_ordinary_product_for_given_probe
end UltimateL.Intro.WeakCollapse
