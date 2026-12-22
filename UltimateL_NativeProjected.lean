import UltimateL_NativeRestriction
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
    (branches : Alternatives (j := j) n zC ω δ V P)
    (wf : WellFounded N.mem) (w : W.Models KP)
    (d : (extension_l M (ZFC.models_zf_l zC) P R P (Induced M N j P)).Domain → W.Domain)
    (fd : ∀ a y, W.mem y (d a) ↔ ∃ t, (extension_l M (ZFC.models_zf_l zC) P R P
      (Induced M N j P)).mem t a ∧ d t = y)

include el order g hw wδ reg strong rank branches wf w fd

theorem in_actual_extension (ι : N.Domain → W.Domain)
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
  obtain ⟨a,_,D',_,da,_,_,rangeD⟩ := restriction el n zC order g zE ei ef w.1 ι fi d fd
    hw wδ reg strong rank branches wf filterSet T
  exact ⟨zE,ambient_in_extension el n zC order g zE ei ef w.1 ι fi d fd
    hw wδ reg strong rank branches wf filterSet,a,D',da,rangeD⟩

variable (zD : D.Models ZFC) {a : Prelim.Parameters D} {P₀ R₀ D₀ T₀ G₀ : D.Domain}
    {H : D.Domain → Prop}
local notation "I₀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zD))

theorem recover_projected (di : Function.Injective d)
    (ι : N.Domain → D.Domain)
    (fi : ∀ x y, D.mem y (ι x) ↔ ∃ t, N.mem t x ∧ ι t = y)
    (theta : ∀ x, D.mem x a.thetaRank ↔ ∃ t, ι t = x)
    (τ : D.Domain → W.Domain) (it : Function.Injective τ)
    (ft : ∀ x y, W.mem y (τ x) ↔ ∃ t, D.mem t x ∧ τ t = y)
    (low : ∀ x, unionK D H x ↔ ∃ t, M.mem t T ∧ ι (j t) = x)
    (data : a.RankData I₀) (std : Omega_std_d a.omega)
    (carrier : ∀ L, D.mem L P₀ ↔ a.LowCond I₀ L)
    (ord : ∀ X Y, Entry_d D X Y R₀ ↔ D.mem X P₀ ∧ D.mem Y P₀ ∧
      Prelim.EndExt D a.delta (V_d I₀) X Y)
    (rel : D.IsSetRelationOn I₀ R₀ P₀) (gen : Generic_d D P₀ R₀ P₀ H)
    (sk : SkolemGraph I₀ a.omega a.low D₀ T₀ G₀ a.relation)
    (closed : ∀ L, D.mem L P₀ → Fc_closed_d I₀ a.omega T₀ G₀ L) :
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
  obtain ⟨zE,ambient,_,U,_,ran⟩ := in_actual_extension el n zC order g hw wδ reg strong rank
    branches wf w d fd (τ ∘ ι) comp T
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
  exact ⟨inside, FilterRecovery.side_generic_in_target zD w zE data std carrier ord rel gen
    sk closed τ it ft d di fd inside hU⟩

end UltimateL.Seed
