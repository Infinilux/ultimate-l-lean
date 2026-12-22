import UltimateL_ProjectedBox
import UltimateL_PrelimLos
import UltimateL_SeedChart

/-!
# A pointwise representative for the directed-closed forcing box

The cardinal used *inside the raw ultrapower* is its own ω₁.
The representative obtained here has the ground ω₁ box at every
point of its (possibly restricted) domain. When its original graph
was bounded by a particular rank, that bound is preserved.
-/
namespace UltimateL.Seed
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.Maximality UltimateL.Sealing UltimateL.CoveringInternal

universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

section
variable (φ : Matrix)

attribute [local simp] pi_closed in
set_predicate OmegaBox / omegaBox_m (b) in M using
    (piCode φ), (pi_closed φ), CM, I, Z.1 satisfies omegaBox_sat_l :=
  ⟪∃ ω κ, Formula.satisfies_isOmega_iff(ω) ∧ Formula.satisfies_isCardinalSuccessor_iff(κ,ω) ∧
    ∀ P Q z, cond_order_sat_l(P,Q,z) → directedClosed_sat_l(P,Q,z,κ) →
    ∀ p ∈ P, ¬ Formula.satisfies_extensionalEq_iff_eq(p,z) → (∃ τ:1,
      check_sat_l(p,b,τ[0]) ∧ force_at_anchor_sat_l(τ,P,Q,z,p,p))⟫
end

theorem omega_box_iff {φ : Matrix} {b ω κ : M.Domain} (hw : M.IsOmega ω)
    (succ : M.IsCardinalSuccessor I κ ω) :
    At M (omegaBox_m φ .newest) b ↔ MatrixDirectedBox CM φ κ b := by
  let ρ : Env M 1 := ⟨fun _ => b,fun _ => b⟩
  refine (omegaBox_sat_l CM φ ρ .newest).trans ?_
  constructor
  · rintro ⟨w,k,ow,ok,h⟩
    have eq := ow.eq_l Z.1 hw
    subst w
    obtain ⟨_,_,unique⟩ := ZF.cardinalSuccessor_existsUnique Z I (hw.isOrdinal (ZF.modelsKP Z))
    have eq' := (unique k ok).trans (unique κ succ).symm
    subst k
    exact h
  · exact fun h => ⟨ω,κ,hw,succ,h⟩

variable {ω δ V P R κ X : M.Domain} {G : M.Domain → Prop} {k : Kind}
    (tower : Tower I k ω δ V P R)
    (gen : Generic_d M P R P G)
local_alias "N" => ft_structure_l Z tower.graph gen
local_alias "CN" => ft_models_zfc_l CM tower.omega tower.rank tower.carrier.refines
  tower.graph gen
local_alias "IN" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))

include tower gen

theorem omega_image {w : N.Domain} (img : Ft_image_d Z tower.graph gen ω w) :
    N.IsOmega w := by
  let ρ : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  let η : Env N 1 := ⟨fun _ => w,fun _ => w⟩
  exact (Formula.satisfies_isOmega_iff η .newest).mp
    ((ft_project_elementary_l CM tower.omega tower.rank tower.carrier.refines
      tower.graph gen _ (Formula.isOmega_freeClosed _ rfl) ρ η (fun _ => img)).mpr
        ((Formula.satisfies_isOmega_iff ρ .newest).mpr tower.omega))

variable {φ : Matrix} (hκ : M.IsCardinalSuccessor I κ ω)
    {w l p : N.Domain} (img : Ft_image_d Z tower.graph gen ω w)
    (succ : N.IsCardinalSuccessor IN l w)
    (box : MatrixDirectedBox CN φ l p)
include hκ img succ box

/-- No external copy or chosen representative of p is needed here. -/
theorem pointwise_box :
    ∃ r : Ft_rep_m I G, ft_class_l Z tower.graph gen r = p ∧
      ∀ t b, Rd_entry_d t b r.graph → MatrixDirectedBox CM φ κ b := by
  have h := (omega_box_iff CN (omega_image CM tower gen img) succ).mpr box
  obtain ⟨r,eq,ok⟩ := representative_of_truth CM tower gen p
    (omegaBox_m_freeClosed φ _ rfl) h
  exact ⟨r,eq,fun t b tb => (omega_box_iff CM tower.omega hκ).mp (ok t b tb)⟩

/-- If the original representation is bounded, use restriction rather
than choosing a different arbitrary representative. -/
theorem pointwise_box_bounded {f : Ft_rep_m I G}
    (closed : ∀ p f, M.mem p P → Fn0_d p X f → M.mem f X)
    (bf : Fe_bounded_d Z X f) (fp : ft_class_l Z tower.graph gen f = p) :
    ∃ r : Ft_rep_m I G, ft_class_l Z tower.graph gen r = p ∧ Fe_bounded_d Z X r ∧
      ∀ t b, Rd_entry_d t b r.graph → MatrixDirectedBox CM φ κ b := by
  have h := (omega_box_iff CN (omega_image CM tower gen img) succ).mpr box
  obtain ⟨r,_,_,rest,eq,ok⟩ := restrict_truthSet CM tower gen f
    (omegaBox_m_freeClosed φ _ rfl) (fp.symm ▸ h)
  have fn : Fn0_d r.condition X r.graph := by
    refine fn0_of_function_l (ZF.modelsKP Z) ⟨r.function,r.domain,?_⟩
    intro t ht
    obtain ⟨y,ty⟩ := (r.domain t).mp ht
    exact ⟨y,(bf.2.bound_l ((rest.2 t y).mp ty).2).2,ty⟩
  exact ⟨r,eq.trans fp,⟨closed _ _ (gen.proper _ r.generic).1 fn,fn⟩,
    fun t b tb => (omega_box_iff CM tower.omega hκ).mp (ok t b tb)⟩

/-- The chosen presentation may store a different representative for
the very same class. Keep the displayed collapse value unchanged. -/
theorem collapse_box {E : Structure.{u}} {e : M.Domain → E.Domain}
    {q h a : E.Domain}
    (closed : ∀ p f, M.mem p P → Fn0_d p X f → M.mem f X)
    (coll : Fe_collapse_d Z tower.graph gen e X q h p a) :
    ∃ r : Ft_rep_m I G, Fe_bounded_d Z X r ∧
      Fe_collapse_d Z tower.graph gen e X q h (ft_class_l Z tower.graph gen r) a ∧
      ∀ t b, Rd_entry_d t b r.graph → MatrixDirectedBox CM φ κ b := by
  obtain ⟨_,⟨f,bf,fp,_⟩,_⟩ := id coll
  obtain ⟨r,eq,br,ok⟩ := pointwise_box_bounded CM tower gen hκ img succ box closed bf fp
  exact ⟨r,br,eq.symm ▸ coll,ok⟩

omit hκ img succ box gen in
/-- All functions from tower conditions into Vθ are again in Vθ,
for θ ≥ δ regular. In particular no large rank beyond δ is needed
for the full-tower application to the bounded collapse. -/
theorem closed_graphs (wd : M.mem ω δ)
    (reg : M.IsRegularCardinal I δ) (strong : M.IsStrongLimitCardinal I δ)
    {θ : M.Domain} (lt : M.MemberSubset δ θ) (regular : M.IsRegularCardinal I θ)
    (rank : V_d I θ X) :
    ∀ p f, M.mem p P → Fn0_d p X f → M.mem f X := by
  intro p f hp hf
  have pv := (tower.carrier.refines.valid _ hp).1
  obtain ⟨μ,md,sm⟩ := ZFC.inaccessible_member_small_l CM tower.omega wd reg strong tower.rank pv
  have px := ZF.v_mono_l I Z tower.rank rank lt _ pv
  obtain ⟨_,_,_,fx⟩ := ZF.v_small_function_l Z regular (lt _ md) sm px rank
    (fn0_function_l (ZF.modelsKP Z) hf)
  exact fx

end UltimateL.Seed
