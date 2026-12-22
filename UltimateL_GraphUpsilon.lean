import UltimateL_InternalFilter
import UltimateL_InternalUpsilon
import UltimateL_PrelimGraphProjected
import UltimateL_SeedUpsilon
import UltimateL_PrelimInternalHeight

/-! # Section 2.17: full rank comparison in arbitrary models

Use the actual inverse collapse graph σ, rather than external induction
on a model's membership relation. Both generic sets are recovered
inside the opposite model before comparing evaluations of small names. -/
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


variable (zD : D.Models ZFC) {a : Prelim.Parameters D} {P₀ R₀ W₀ : D.Domain}
    {H : D.Domain → Prop}
local notation "I₀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zD))

theorem internal_graph_recover_projected (di : Function.Injective d)
    (fixes : ∀ x y, Gval_d M P R P (Induced M N j P) x y → d y = l x)
    (ι : N.Domain → D.Domain) (ii : Function.Injective ι)
    (fi : ∀ x y, D.mem y (ι x) ↔ ∃ t, N.mem t x ∧ ι t = y)
    (theta : ∀ x, D.mem x a.thetaRank ↔ ∃ t, ι t = x)
    (τ : D.Domain → W.Domain) (it : Function.Injective τ)
    (ft : ∀ x y, W.mem y (τ x) ↔ ∃ t, D.mem t x ∧ τ t = y)
    (branches : GraphAlternatives (j := j) n zC l (τ ∘ ι) ω δ V P)
    (graph : ∀ x y, Rd_entry_d (l x) y σ ↔ y = τ (ι (j x)))
    (low : ∀ x, unionK D H x ↔ ∃ t, M.mem t T ∧ ι (j t) = x)
    (data : a.RankData I₀)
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
  exact ⟨inside, FilterRecovery.internal_side_generic_in_target zD (ZF.modelsKP w) zE data lower gen τ it ft d di fd inside hU⟩

end UltimateL.Seed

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
  {P R V δ ω T κ A : M.Domain} {j : M.Domain → N.Domain}
  (el : Pe_d (M := M) (N := N) j) (n : N.Models ZF) (zC : M.Models ZFC)
  (order : OrderGraph M P R) (g : Generic_d M P R P (Induced M N j P))
local notation "Z" => ZFC.models_zf_l zC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))
local notation "E" => extension_l M (ZFC.models_zf_l zC) P R P (Induced M N j P)
variable (zD : D.Models ZFC) {a : Prelim.Parameters D} {P₀ R₀ W₀ : D.Domain}
    {H : D.Domain → Prop}
local notation "ZD" => ZFC.models_zf_l zD
local notation "I₀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zD))
local notation "F" => extension_l D (ZFC.models_zf_l zD) P₀ R₀ P₀ H

variable (ι : N.Domain → D.Domain) (iι : Function.Injective ι)
    (fi : ∀ x y, D.mem y (ι x) ↔ ∃ t, N.mem t x ∧ ι t = y)
    (data : a.RankData (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zD))))
    (top : ι (j κ) = a.lamPlusPlus) (window : ι (j T) = a.low)
include el n iι fi data top window


/-- Assemble the rank computation. The low collapse and induced set are
the outputs of Remark 2.16; the reverse direction is *derived* via the
factor map and the bounded filter definition. -/
theorem graph_two_windows (w : W.Models ZF)
    (θ : ∀ x, D.mem x a.thetaRank ↔ ∃ t, ι t = x)
    (cut : ι (j δ) = a.delta)
    {kind : Prelim.Kind} (tower : Prelim.Tower I kind ω δ V P R)
    (g : Generic_d M P R P (Induced M N j P))
    (reg : M.IsRegularCardinal I δ) (strong : M.IsStrongLimitCardinal I δ)
    (lower : a.Lower I₀ W₀ P₀ R₀) (gen : Generic_d D P₀ R₀ P₀ H)
    (τ : D.Domain → W.Domain) (it : Function.Injective τ)
    (ft : ∀ x y, W.mem y (τ x) ↔ ∃ t, D.mem t x ∧ τ t = y)
    (l : M.Domain → W.Domain) (il : Function.Injective l)
    (fl : ∀ x y, W.mem y (l x) ↔ ∃ t, M.mem t x ∧ l t = y)
    (branches : GraphAlternatives (j := j) (ZF.modelsKP n) zC l (τ ∘ ι) ω δ V P)
    {σ : W.Domain}
    (graph : ∀ x y, Rd_entry_d (l x) y σ ↔ y = τ (ι (j x)))
    (f : (F).Domain → W.Domain) (inj : Function.Injective f)
    (full : ∀ x y, W.mem y (f x) ↔ ∃ b, (F).mem b x ∧ f b = y)
    (fixesF : ∀ x y, Gval_d D P₀ R₀ P₀ H x y → f y = τ x)
    (evF : ∃ Hval, (∀ y, W.mem y Hval ↔ ∃ p, H p ∧ τ p = y) ∧
      Prelim.Evaluates D W P₀ R₀ P₀ H τ Hval f)
    {L U : (F).Domain} (eq : f L = l T)
    (low : ∀ x, unionK D H x ↔ ∃ t, M.mem t T ∧ ι (j t) = x)
    (acc : ∀ y, W.mem y (f U) ↔ ∃ t, Induced M N j P t ∧ l t = y) :
    ∃ m : (E).Domain → W.Domain, Function.Injective m ∧
      (∀ x y, W.mem y (m x) ↔ ∃ b, (E).mem b x ∧ m b = y) ∧
      (∀ x y, Gval_d M P R P (Induced M N j P) x y → m y = l x) ∧
      Aligned (preserves_zf_l tower.order Z g) (preserves_zf_l lower.order ZD gen) m f (l κ) := by
  obtain ⟨m,im,fm,fixes,evM⟩ := Prelim.internal_realize Z w tower.order g l il fl acc
  have ωeq := KP.kp_omega_image_eq_l (ZF.modelsKP n) (ZF.modelsKP ZD) ι iι fi
    (Prelim.elementary_omega el tower.omega) data.towerData.omega
  have wδ : M.mem ω δ := (Prelim.elementary_mem el).mp ((image_member_l ι iι fi).mp (by
    rw [ωeq,cut]; exact data.above))
  obtain ⟨oldD,h,hh⟩ := internal_graph_recover_projected el (ZF.modelsKP n) zC tower.graph g
    tower.omega wδ reg strong tower.rank w m fm zD im fixes ι iι fi θ τ it ft branches graph low data lower gen
  obtain ⟨card,lt,above⟩ := Prelim.collapsed_cardinal (ZF.modelsKP Z) (ZF.modelsKP n)
    ZD el iι fi data cut top tower.omega
  obtain ⟨A,vA⟩ := ZF.v_exists_l I Z card.1
  have sub := below_window el n zC zD ι iι fi data top window vA
  have oldM (x) (hx : M.mem x A) : ∃ u, f u = l x := by
    have tx := (fl T _).mpr ⟨x,sub x hx,rfl⟩
    obtain ⟨u,_,h⟩ := (full L _).mp (eq.symm ▸ tx)
    exact ⟨u,h⟩
  have cmp := (Prelim.internal_collapsed_height (ZF.modelsKP Z) (ZF.modelsKP n) ZD el iι fi
    data top ⟨σ,graph⟩ w il fl it ft).2
  have ωκ := (image_member_l ι iι fi).mpr ((Prelim.elementary_mem el).mpr above)
  rw [ωeq,top] at ωκ
  have θω := data.thetaRegular.isCardinal.1.transitive _ data.thetaAbove _
    ((v_ordinal_l _ data.lowRank).transitive _
      (Prelim.add_omega_limit I₀ ZD data.towerData.omega data.lamSuccSucc.1.1 data.lowSum).1 _ ωκ)
  have carrier (x) : D.mem x P₀ → a.LowCond I₀ x := lower.sound ZD
  have small := (FilterRecovery.internal_poset_in_window zD data carrier lower.relation).1
  obtain ⟨Hval,hv,evF⟩ := evF
  have heq : Hval = m h := w.1.eq_of_same_members _ _ (fun y => (hv y).trans (hh y).symm)
  rw [heq] at evF
  obtain ⟨c,A₁,c',A₂,_,rest⟩ := RankTransfer.internal_upsilon Z ZD w l il fl τ it ft
    tower.order g lower.order gen m im fm f inj full fixes fixesF tower.omega above card vA
    (tower.in_window Z lt vA) data.towerData.omega θω data.thetaRegular.isCardinal
    data.middleRank small cmp oldM oldD evM evF
  exact ⟨m,im,fm,fixes,c,A₁,c',A₂,rest⟩

end UltimateL.Seed
