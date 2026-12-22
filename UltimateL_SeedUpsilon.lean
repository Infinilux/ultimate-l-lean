import UltimateL_NativeProjected
import UltimateL_NativeUpsilon
import UltimateL_PrelimCutTransfer
import UltimateL_ProjectedValue

/-! # Deriving the hypotheses of Υ from the actual tower and projection -/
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
variable (zD : D.Models ZFC) {a : Prelim.Parameters D} {P₀ R₀ D₀ T₀ G₀ : D.Domain}
    {H : D.Domain → Prop}
local notation "ZD" => ZFC.models_zf_l zD
local notation "I₀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zD))
local notation "F" => extension_l D (ZFC.models_zf_l zD) P₀ R₀ P₀ H

variable (ι : N.Domain → D.Domain) (iι : Function.Injective ι)
    (fi : ∀ x y, D.mem y (ι x) ↔ ∃ t, N.mem t x ∧ ι t = y)
    (data : a.RankData (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zD))))
    (top : ι (j κ) = a.lamPlusPlus) (window : ι (j T) = a.low)
include el n iι fi data top window

/-- Every old name used below the collapsed λ⁺⁺ lies in the low
collapse, even though the low object itself is indexed by λ⁺⁺ + ω. -/
theorem below_window (rank : V_d I κ A) : M.MemberSubset A T := by
  let ρ : Env M 2 := ⟨Fin.cases κ (fun _ => A),fun _ => A⟩
  have rank' : V_d (kp_pair_l (ZF.modelsKP n)) (j κ) (j A) := by
    let φ := (v_m kpair_convention_l (.bound 0) (.bound 1) : Formula 1 2)
    have sat := (v_sat_l I Z.1 ρ (.bound 0) (.bound 1)).mpr rank
    exact (v_sat_l (kp_pair_l (ZF.modelsKP n)) n.1 (image_env_l j ρ) (.bound 0) (.bound 1)).mp
      ((el φ (by simp -implicitDefEqProofs [φ]) ρ).mp sat)
  obtain ⟨B,vB⟩ := ZF.v_exists_l I₀ ZD data.lamSuccSucc.1.1
  have h := (Prelim.add_omega_limit I₀ ZD data.towerData.omega data.lamSuccSucc.1.1 data.lowSum).1
  have low := ZF.v_mono_l I₀ ZD vB data.lowRank
    ((v_ordinal_l I₀ data.lowRank).transitive.memberSubset h)
  have move := rk_image_mem_l n ZD ι iι fi rank' (top.symm ▸ vB)
  intro x hx
  apply (Prelim.elementary_mem el).mp
  apply (image_member_l ι iι fi).mp
  rw [window]
  exact low _ ((move _).mp ((Prelim.elementary_mem el).mpr hx))

/-- Both rank sets as one and the same set of the common environment. -/
def Aligned {X : Structure.{u}} {Y : Structure.{v}} (x : X.Models ZF) (y : Y.Models ZF)
    (m : X.Domain → W.Domain) (f : Y.Domain → W.Domain) (α : W.Domain) : Prop :=
  ∃ c U : X.Domain, ∃ c' U' : Y.Domain, m c = α ∧ f c' = α ∧
    V_d (kp_pair_l (ZF.modelsKP x)) c U ∧ V_d (kp_pair_l (ZF.modelsKP y)) c' U' ∧
    m U = f U'

/-- Assemble the rank computation. The low collapse and induced set are
the outputs of Remark 2.16; the reverse direction is *derived* via the
factor map and the bounded filter definition. -/
theorem two_windows (w : W.Models ZF) (wf : WellFounded D.mem)
    (θ : ∀ x, D.mem x a.thetaRank ↔ ∃ t, ι t = x)
    (cut : ι (j δ) = a.delta)
    {kind : Prelim.Kind} (tower : Prelim.Tower I kind ω δ V P R)
    (g : Generic_d M P R P (Induced M N j P))
    (reg : M.IsRegularCardinal I δ) (strong : M.IsStrongLimitCardinal I δ)
    (branches : Alternatives (j := j) (ZF.modelsKP n) zC ω δ V P)
    (std : Omega_std_d a.omega)
    (carrier : ∀ L, D.mem L P₀ ↔ a.LowCond I₀ L)
    (ord : ∀ X Y, Entry_d D X Y R₀ ↔ D.mem X P₀ ∧ D.mem Y P₀ ∧
      Prelim.EndExt D a.delta (V_d I₀) X Y)
    (rel : D.IsSetRelationOn I₀ R₀ P₀) (oh : Cond_order_d D P₀ R₀ P₀)
    (gen : Generic_d D P₀ R₀ P₀ H)
    (sk : SkolemGraph I₀ a.omega a.low D₀ T₀ G₀ a.relation)
    (closed : ∀ L, D.mem L P₀ → Fc_closed_d I₀ a.omega T₀ G₀ L)
    (τ : D.Domain → W.Domain) (it : Function.Injective τ)
    (ft : ∀ x y, W.mem y (τ x) ↔ ∃ t, D.mem t x ∧ τ t = y)
    (l : M.Domain → W.Domain) (il : Function.Injective l)
    (fl : ∀ x y, W.mem y (l x) ↔ ∃ t, M.mem t x ∧ l t = y)
    (f : (F).Domain → W.Domain) (inj : Function.Injective f)
    (full : ∀ x y, W.mem y (f x) ↔ ∃ b, (F).mem b x ∧ f b = y)
    {L U : (F).Domain} (eq : f L = l T)
    (low : ∀ x, unionK D H x ↔ ∃ t, M.mem t T ∧ ι (j t) = x)
    (acc : ∀ y, W.mem y (f U) ↔ ∃ t, Induced M N j P t ∧ l t = y) :
    ∃ m : (E).Domain → W.Domain, Function.Injective m ∧
      (∀ x y, W.mem y (m x) ↔ ∃ b, (E).mem b x ∧ m b = y) ∧
      (∀ x y, Gval_d M P R P (Induced M N j P) x y → m y = l x) ∧
      Aligned (preserves_zf_l tower.order Z g) (preserves_zf_l oh ZD gen) m f (l κ) := by
  have wfN : WellFounded N.mem :=
    Subrelation.wf (fun {_ _} h => (image_member_l ι iι fi).mpr h) (InvImage.wf ι wf)
  have wfM : WellFounded M.mem :=
    Subrelation.wf (fun {_ _} h => (Prelim.elementary_mem el).mpr h) (InvImage.wf j wfN)
  obtain ⟨m,im,fm,fixes⟩ := RankTransfer.realize Z w tower.order g l il fl acc wfM
  have ωeq := KP.kp_omega_image_eq_l (ZF.modelsKP n) (ZF.modelsKP ZD) ι iι fi
    (Prelim.elementary_omega el tower.omega) data.towerData.omega
  have wδ : M.mem ω δ := (Prelim.elementary_mem el).mp ((image_member_l ι iι fi).mp (by
    rw [ωeq,cut]; exact data.above))
  obtain ⟨oldD,_,hh⟩ := recover_projected el (ZF.modelsKP n) zC tower.graph g
    tower.omega wδ reg strong tower.rank branches wfN (ZF.modelsKP w) m fm zD
    im ι fi θ τ it ft low data std carrier ord rel gen sk closed
  obtain ⟨card,lt,above⟩ := Prelim.collapsed_cardinal (ZF.modelsKP Z) (ZF.modelsKP n)
    ZD el iι fi data cut top tower.omega
  obtain ⟨A,vA⟩ := ZF.v_exists_l I Z card.1
  have sub := below_window el n zC zD ι iι fi data top window vA
  have oldM (x) (hx : M.mem x A) : ∃ u, f u = l x := by
    have tx := (fl T _).mpr ⟨x,sub x hx,rfl⟩
    obtain ⟨u,_,h⟩ := (full L _).mp (eq.symm ▸ tx)
    exact ⟨u,h⟩
  have cmp := (Prelim.collapsed_height (ZF.modelsKP Z) (ZF.modelsKP n) ZD el iι fi
    data top wfN (ZF.modelsKP w) il fl it ft).2
  have ωκ := (image_member_l ι iι fi).mpr ((Prelim.elementary_mem el).mpr above)
  rw [ωeq,top] at ωκ
  have θω := data.thetaRegular.isCardinal.1.transitive _ data.thetaAbove _
    ((v_ordinal_l _ data.lowRank).transitive _
      (Prelim.add_omega_limit I₀ ZD data.towerData.omega data.lamSuccSucc.1.1 data.lowSum).1 _ ωκ)
  have small := (FilterRecovery.poset_in_window zD data carrier rel).1
  obtain ⟨c,A₁,c',A₂,_,rest⟩ := RankTransfer.upsilon Z ZD w l il fl τ it ft
    tower.order g oh gen m im fm f inj full wfM wf tower.omega above card vA
    (tower.in_window Z lt vA) data.towerData.omega θω data.thetaRegular.isCardinal
    data.middleRank small cmp oldM oldD acc hh
  exact ⟨m,im,fm,fixes,c,A₁,c',A₂,rest⟩

end UltimateL.Seed
