import UltimateL_PrelimGraphRestriction
import UltimateL_SideGenericSet

/-!
# Claim 2.17.3 through inclusion of H in the actual local extension

The role of the larger forcing K is confined to identifying the low
trace. Its projected generic H is the one whose old order and carrier
lie in VΘ. We use exactly this H, not K, in the statement below.
-/
namespace UltimateL.Seed
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.CollapseTrace UltimateL.CoveringInternal UltimateL.CaptureModel
universe u v w z
variable {M : Structure.{u}} {N : Structure.{v}} {W : Structure.{w}} {D : Structure.{z}}
  {P R V δ ω T : M.Domain} {j : M.Domain → N.Domain}
  (el : Pe_d (M := M) (N := N) j) (n : N.Models KP) (zC : M.Models ZFC)
  (order : OrderGraph M P R) (g : Generic_d M P R P (Induced M N j P))
local notation "Z" => ZFC.models_zf_l zC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))
local notation "E" => extension_l M (ZFC.models_zf_l zC) P R P (Induced M N j P)

variable (hw : M.IsOmega ω) (wδ : M.mem ω δ)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))) δ)
    (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))) δ)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))) δ V)
    (w : W.Models ZF)
    (d : (extension_l M (ZFC.models_zf_l zC) P R P (Induced M N j P)).Domain → W.Domain)
    (fd : ∀ a y, W.mem y (d a) ↔ ∃ t, (extension_l M (ZFC.models_zf_l zC) P R P
      (Induced M N j P)).mem t a ∧ d t = y)

    {l : M.Domain → W.Domain} {σ : W.Domain}
include el order g hw wδ reg strong rank w fd

theorem graph_in_actual_extension
    (di : Function.Injective d)
    (fixes : ∀ x y, Gval_d M P R P (Induced M N j P) x y → d y = l x)
    (ι : N.Domain → W.Domain) (ii : Function.Injective ι)
    (branches : GraphAlternatives (j := j) n zC l ι ω δ V P)
    (graph : ∀ x y, Rd_entry_d (l x) y σ ↔ y = ι (j x))
    (fi : ∀ a y, W.mem y (ι a) ↔ ∃ t, N.mem t a ∧ ι t = y) (T : M.Domain) :
    (E).Models ZF ∧ (∀ x, ∃ y, d y = ι x) ∧
    ∃ a D' : (E).Domain, d a = ι (j T) ∧
      (∀ z, W.mem z (d D') ↔ ∃ x, M.mem x T ∧ ι (j x) = z) := by
  have O : Cond_order_d M P R P := by
    rcases branches with ⟨full,_⟩ | ⟨cnt,_⟩
    · exact ft_order_l Z full order
    · exact ct_order_l Z cnt order
  have zE := preserves_zf_l O Z g
  obtain ⟨p,hp⟩ := g.inhabited
  obtain ⟨e,checks,ef,ei⟩ := check_map_l O Z g hp
  have ground a := (gval_check_map_l O Z g hp e checks a (e a)).mpr rfl
  obtain ⟨J,filterSet,_⟩ := g.value_set_l Z O e ground
  have eq : (fun x => d (e x)) = l := funext (fun x => fixes x _ (ground x))
  rw [← eq] at branches graph
  obtain ⟨a,_,D',_,da,_,_,rangeD⟩ := graph_restriction el n zC order g zE ei ef w ι fi d di fd
    hw wδ reg strong rank ii branches graph filterSet T
  exact ⟨zE,graph_ambient_in_extension el n zC order g zE ei ef w ι fi d di fd
    hw wδ reg strong rank ii branches graph filterSet,a,D',da,rangeD⟩

variable (zD : D.Models ZFC) {a : Prelim.Parameters D} {P₀ R₀ W₀ : D.Domain}
    {H : D.Domain → Prop}
local notation "I₀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zD))

theorem graph_recover_projected (di : Function.Injective d)
    (fixes : ∀ x y, Gval_d M P R P (Induced M N j P) x y → d y = l x)
    (ι : N.Domain → D.Domain) (ii : Function.Injective ι)
    (fi : ∀ x y, D.mem y (ι x) ↔ ∃ t, N.mem t x ∧ ι t = y)
    (theta : ∀ x, D.mem x a.thetaRank ↔ ∃ t, ι t = x)
    (τ : D.Domain → W.Domain) (it : Function.Injective τ)
    (ft : ∀ x y, W.mem y (τ x) ↔ ∃ t, D.mem t x ∧ τ t = y)
    (branches : GraphAlternatives (j := j) n zC l (τ ∘ ι) ω δ V P)
    (graph : ∀ x y, Rd_entry_d (l x) y σ ↔ y = τ (ι (j x)))
    (low : ∀ x, unionK D H x ↔ ∃ t, M.mem t T ∧ ι (j t) = x)
    (data : a.RankData I₀) (std : Omega_std_d a.omega)
    (lower : a.Lower I₀ W₀ P₀ R₀) (gen : Generic_d D P₀ R₀ P₀ H) :
    (∀ x, D.mem x a.thetaRank → ∃ y, d y = τ x) ∧
      ∃ h : (E).Domain, ∀ y, W.mem y (d h) ↔ ∃ X, H X ∧ τ X = y := by
  have comp (x y) : W.mem y ((τ ∘ ι) x) ↔ ∃ t, N.mem t x ∧ (τ ∘ ι) t = y := by
    rw [Function.comp_apply,ft]
    constructor
    · rintro ⟨s,hs,rfl⟩
      obtain ⟨t,ht,rfl⟩ := (fi x s).mp hs
      exact ⟨t,ht,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨_,(fi x _).mpr ⟨t,ht,rfl⟩,rfl⟩
  obtain ⟨zE,ambient,_,U,_,ran⟩ := graph_in_actual_extension el n zC order g hw wδ reg strong rank
    w d fd di fixes (τ ∘ ι) (it.comp ii) branches graph comp T
  have inside (x) (hx : D.mem x a.thetaRank) : ∃ y, d y = τ x := by
    obtain ⟨t,rfl⟩ := (theta x).mp hx
    exact ambient t
  have hU : RealizesUnion D W τ H (d U) := by
    intro y
    rw [ran]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨_,(low _).mpr ⟨t,ht,rfl⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨t,ht,rfl⟩ := (low x).mp hx
      exact ⟨t,ht,rfl⟩
  exact ⟨inside, FilterRecovery.side_generic_in_target zD (ZF.modelsKP w) zE data std lower gen τ it ft d di fd inside hU⟩

end UltimateL.Seed
