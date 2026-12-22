import UltimateL_FullMapMaximality
import UltimateL_SeedBox

/-!
# The δ-directed-closed version, for arbitrary parameters

Take the ordered pair of arguments (j δ, p) into the raw quotient.
The first coordinate is represented by a constant, so the result of
Łoś is the literal ground δ-box. The second coordinate is reindexed
to the stronger joint condition, rather than mistaken for its old
restriction. In particular the box cardinal in the target may be δ
itself, not just its image j δ.
-/
namespace UltimateL.Seed
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.Maximality UltimateL.Sealing UltimateL.CoveringInternal
open UltimateL.Intro

universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

section
variable (φ : Matrix)

attribute [local simp] pi_closed in
set_predicate BinaryBox / binaryBox_m (κ b) in M using
    (piCode φ), (pi_closed φ), CM, Z.1 satisfies binaryBox_sat_l :=
  ⟪∀ P Q z, cond_order_sat_l(P,Q,z) → directedClosed_sat_l(P,Q,z,κ) →
    ∀ p ∈ P, ¬ Formula.satisfies_extensionalEq_iff_eq(p,z) → (∃ τ:1,
      check_sat_l(p,b,τ[0]) ∧ force_at_anchor_sat_l(τ,P,Q,z,p,p))⟫
end

variable {ω δ V P R X : M.Domain} {G : M.Domain → Prop} {k : Kind}
    (tower : Tower I k ω δ V P R)
    (gen : Generic_d M P R P G)
local_alias "N" => ft_structure_l Z tower.graph gen
local_alias "CN" => ft_models_zfc_l CM tower.omega tower.rank tower.carrier.refines
  tower.graph gen
local_alias "IN" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))

theorem stronger_box {φ : Matrix} {l d p : M.Domain}
    (sub : M.MemberSubset l d) (box : MatrixDirectedBox CM φ l p) :
    MatrixDirectedBox CM φ d p :=
  fun B Q z ord cl => box B Q z ord (fun α al => cl α (sub α al))

include tower gen in
private theorem reindex_box {φ : Matrix} (f : Ft_rep_m I G) {q : M.Domain}
    (hq : G q) (below : Ft_le_d (M := M) q f.condition)
    (point : ∀ z, M.mem z q → ∃ x, Stationary.Ft_eval_d I f z x ∧
      MatrixDirectedBox CM φ δ x) :
    ∃ r : Ft_rep_m I G, ft_class_l Z tower.graph gen r = ft_class_l Z tower.graph gen f ∧
      ∀ t b, Rd_entry_d t b r.graph → MatrixDirectedBox CM φ δ b := by
  have m := ZF.modelsKP Z
  obtain ⟨A,ua⟩ := KP.exists_union m f.graph
  obtain ⟨B,ub⟩ := KP.exists_union m A
  have bound (z x) (_ : M.mem z q) (hx : Stationary.Ft_eval_d I f z x) : M.mem x B := by
    obtain ⟨_,_,⟨t,⟨_,v,_,tt,pair⟩,tf⟩⟩ := hx
    exact (ub _).mpr ⟨v,(ua _).mpr ⟨t,tf,(pair v).mpr (.inr rfl)⟩,(tt x).mpr (.inr rfl)⟩
  obtain ⟨F,hF,graph⟩ := ft_eval_function_l I Z
    (fun z hz => (point z hz).imp fun _ h => h.1) bound
  obtain ⟨Y,uy⟩ := KP.exists_union m q
  let r : Ft_rep_m I G := ⟨q,Y,uy,F,hF.1,hF.2.1,hq⟩
  refine ⟨r,(ft_class_eq_l Z tower.graph gen r f).mpr
    ⟨q,hq,ft_le_refl_l uy,below,?_⟩,?_⟩
  · intro z hz
    obtain ⟨x,hx,_⟩ := point z hz
    exact ⟨x,x,(r.eval_at_l I Z.1 hz).mpr ((graph _ _).mpr ⟨hz,hx⟩),hx,rfl⟩
  · intro t b tb
    obtain ⟨ht,ev⟩ := (graph _ _).mp tb
    obtain ⟨x,ex,bx⟩ := point _ ht
    exact f.eval_unique_l I Z.1 ex ev ▸ bx

include tower gen in
theorem pointwise_box_at {φ : Matrix} {l d p : N.Domain}
    (img : Ft_image_d Z tower.graph gen δ d)
    (sub : N.MemberSubset l d) (box : MatrixDirectedBox CN φ l p) :
    ∃ r : Ft_rep_m I G, ft_class_l Z tower.graph gen r = p ∧
      ∀ t b, Rd_entry_d t b r.graph → MatrixDirectedBox CM φ δ b := by
  have big := stronger_box CN sub box
  obtain ⟨c,hc,rfl⟩ := img
  have rp : ∃ f : Ft_rep_m I G, ft_class_l Z tower.graph gen f = p := by
    induction p using Quotient.inductionOn with
    | h f => exact ⟨f,rfl⟩
  obtain ⟨f,fp⟩ := rp
  rw [← fp] at big
  let r : Fin 2 → Ft_rep_m I G := Fin.cases f (fun _ => c)
  let ρ : Env N 2 := ⟨fun i => ft_class_l Z tower.graph gen (r i),fun _ => p⟩
  let ψ : Formula 1 2 := binaryBox_m φ (.bound 1) .newest
  have closed : ψ.FreeClosed := binaryBox_m_freeClosed φ _ _ rfl rfl
  have sat : Formula.satisfies ρ ψ :=
    (binaryBox_sat_l CN φ ρ (.bound 1) .newest).mpr big
  obtain ⟨q,hq,cv,ok⟩ :=
    (ft_los_l CM tower.omega tower.rank tower.carrier.refines tower.graph gen
      (source_core_l ψ) (source_core_closed_l ψ closed) r ρ (fun _ => rfl) δ).mp
        ((source_core_sat_l ψ ρ).mpr sat)
  rw [← fp]
  refine reindex_box CM tower gen f hq (cv 0) ?_
  intro z hz
  obtain ⟨v,ev,t⟩ := ok z hz
  have eq : v 1 = δ := c.eval_unique_l I Z.1 (ev 1) (hc.eval_l Z (cv 1) hz)
  let η : Env M 2 := ⟨v,fun _ => δ⟩
  have b : MatrixDirectedBox CM φ (v 1) (v 0) :=
    (binaryBox_sat_l CM φ η (.bound 1) .newest).mp ((source_core_sat_l ψ η).mp t)
  exact ⟨v 0,ev 0,eq ▸ b⟩

variable (wf : WellFounded M.mem) (enum : Nat → M.Domain)
    (onto : Function.Surjective enum) (high : UnboundedInaccessibles CM)
    (sc : SupercompactAt I δ)
local_alias "D" => extension_l M Z P R P G

include tower gen wf onto high sc

/-- All parameters in a full copy, not merely elements of j(Vδ).
The copy is still explicit; this statement does not conjure a class
embedding from the rank-restricted one. -/
theorem full_map_delta (full : k = .full) (i : FullMap N D)
    {φ : Matrix} {l d p : N.Domain} (img : Ft_image_d Z tower.graph gen δ d)
    (sub : N.MemberSubset l d) (box : MatrixDirectedBox CN φ l p) :
    Maximality.Sat D φ (i.map p) := by
  obtain ⟨r,eq,ok⟩ := pointwise_box_at CM tower gen img sub box
  rw [←eq]
  exact full_map_maximality_with_inaccessibles CM wf enum onto high sc tower gen i r δ ok
    ⟨fun _ => .inl rfl,fun ct => by cases ct.symm.trans full⟩

end UltimateL.Seed
