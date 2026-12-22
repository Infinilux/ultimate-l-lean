import UltimateL_CaptureReflection
import UltimateL_CanonicalCover
import UltimateL_GenericWindow

/-!
# Corollary 2.9 in the high side forcing

For each predense set the pointwise lifting conclusion of Lemma 2.8
is enough. We separate the capture set in the ground model, use the
actual genericity predicate, and prove the captured trace survives
directed union. No external truth predicate is used in separation.
-/

namespace UltimateL.CoveringInternal
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim
open UltimateL.CaptureModel
open UltimateL.CollapseTrace

open UltimateL.GenericCriterion
universe u
variable {M : Structure.{u}} {a : Parameters M} (C : M.Models ZFC)
    {p δ A V θ X P R : M.Domain} {K : M.Domain → Prop} {r : M.Domain → M.Domain → Prop}
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

/-- A member of the model below Vδ has a rank bound already in the model.
We read the hierarchy formula in Vθ and never assume X is rank-closed. -/
theorem old_low (rank : V_d I θ A) (lim : M.IsLimitOrdinal θ)
    (ex : Elem M r A X) (dx : M.mem δ X) (px : M.mem p X)
    (rv : V_d I δ V) (ld : M.IsLimitOrdinal δ) (pv : M.mem p V) :
    Low M δ (V_d I) X p := by
  let na : Nonempty {x // M.mem x A} := ⟨⟨δ,ex.1 _ dx⟩⟩
  let φ : Formula 1 3 := .conj (.mem .newest (.bound 2))
    (.existsE (.conj (v_sigma_m (.bound 1) .newest) (.mem (.bound 2) .newest)))
  have fc : φ.FreeClosed := ⟨⟨rfl,rfl⟩,v_sigma_m_freeClosed _ _ rfl rfl,rfl,rfl⟩
  obtain ⟨ψ,read⟩ := read_project.{u} φ fc
  let arg : Fin 2 → M.Domain := push p (fun _ => δ)
  have ax : ∀ i, M.mem (arg i) X := push_mem px (fun _ => dx)
  have tr := v_transitive_l I rank
  have read₁ (β : M.Domain) (ba : M.mem β A) :
      Sat M r A ψ (push β arg) ↔ M.mem β δ ∧ ∃ W, V_d I β W ∧ M.mem p W := by
    let ρ : Env (rt_model_l A na) 3 :=
      ⟨fun i => ⟨push β arg i,push_mem ba (fun i => ex.1 _ (ax i)) i⟩,fun _ => ⟨β,ba⟩⟩
    refine (read r ρ).trans ?_
    unfold φ
    rw [Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_exists_iff]
    refine and_congr Iff.rfl ?_
    constructor
    · rintro ⟨W,sat⟩
      rw [Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,vr_sat_l (ZF.modelsKP Z) tr na] at sat
      exact ⟨W.val,(relative_rank_iff Z lim rank ba W.property).mp sat.1,sat.2⟩
    · rintro ⟨W,rw',pw⟩
      have wa := ZF.v_mem_l I Z rw' rank
        (ZF.v_ordinal_height_l Z rank (v_ordinal_l I rw') ba)
      refine ⟨⟨W,wa⟩,?_⟩
      rw [Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,vr_sat_l (ZF.modelsKP Z) tr na]
      exact ⟨(relative_rank_iff Z lim rank ba wa).mpr rw',pw⟩
  obtain ⟨β,W,bd,rw',pw⟩ := (ZF.v_limit_mem_l I Z rv ld.2.2 p).mp pv
  have ba := tr _ (ex.1 _ dx) _ bd
  obtain ⟨b,bx,hb⟩ := (tarskiVaught M r A X ex.1).mp ex ψ arg ax
    ⟨β,ba,(read₁ β ba).mpr ⟨bd,W,rw',pw⟩⟩
  exact ⟨b,bx,(read₁ b (ex.1 _ bx)).mp hb⟩

theorem stable_capture (data : a.RankData I)
    (side : Side a I P R) (gen : Generic_d M P R P K)
    (kx : K X) (hp : M.mem p a.towerRank)
    (cap : Capture.captures (towerSupport M) (towerMember M) (members M X) p) :
    Capture.captures (towerSupport M) (towerMember M) (unionK M K) p := by
  have hx := (side.carrier X).mp (gen.proper X kx).1
  have lim := (add_omega_limit I Z data.towerData.omega
    data.thetaRegular.isCardinal.1 data.highSum).2
  obtain ⟨β,bx,bd,W,rv,pw⟩ := old_low C data.highRank lim hx.1
    (hx.2.1 a.delta (by simp [Parameters.highNames])) cap.1 data.towerData.rank
    data.towerData.limit hp
  have tr := v_transitive_l I rv
  have eq : Capture.trace (unionK M K) (towerSupport M p) =
      Capture.trace (members M X) (towerSupport M p) := by
    apply Capture.trace_eq
    rintro x ⟨t,tp,xt⟩
    refine ⟨?_, fun h => ⟨X,kx,h⟩⟩
    rintro ⟨Y,ky,xy⟩
    obtain ⟨H,_,hx,hy⟩ := gen.directed X Y kx ky
    exact ((side.order H X).mp hx).2.2.2 x
      ⟨β,bx,bd,W,rv,tr _ (tr _ pw _ tp) _ xt⟩ (((side.order H Y).mp hy).2.2.1 x xy)
  exact ⟨⟨X,kx,cap.1⟩,eq.symm ▸ cap.2⟩

/-- This is the pointwise extension conclusion needed from 2.8, not
a dense-set or genericity assumption. -/
def CaptureLift {𝒞 : OrderedPairConvention} (a : Parameters M) (J : 𝒞.Interpretation M) : Prop :=
  ∀ E, TowerPredense J a.kind a.omega a.towerRank E → Sub M E a.towerRank →
    ∀ X, a.HighCond J X → M.mem E X →
      ∃ Y, a.HighCond J Y ∧ EndExt M a.delta (V_d J) Y X ∧ Ch_capture_d E Y

def CapturesAll {𝒞 : OrderedPairConvention} (a : Parameters M) (J : 𝒞.Interpretation M)
    (U : M.Domain → Prop) : Prop :=
  ∀ E, TowerPredense J a.kind a.omega a.towerRank E → Sub M E a.towerRank →
    U E → Capture.meets (towerSupport M) (towerMember M) U (members M E)

theorem corollary_2_9_native (data : a.RankData I)
    (side : Side a I P R) (gen : Generic_d M P R P K) (lift : CaptureLift a I) :
    CapturesAll a I (unionK M K) := by
  rintro E pred sub ⟨X,kx,ex⟩
  obtainₛ B,read := ⟪Y ∈ P | Ch_capture_d(E,Y)⟫
  have den : Dense_d M P R P (fun Y => M.mem Y B) X := by
    intro T tx
    have xt := ((side.order T X).mp tx.2.2).2.2.1
    obtain ⟨Y,hY,ext,cap⟩ := lift E pred sub T ((side.carrier T).mp tx.1) (xt E ex)
    have yp := (side.carrier Y).mpr hY
    exact ⟨Y,⟨yp,fun h => KP.mem_irrefl_d (ZF.modelsKP Z) P (h ▸ yp),
      (side.order Y T).mpr ⟨yp,tx.1,ext⟩⟩,(read Y).mpr ⟨yp,cap⟩⟩
  obtain ⟨Y,ky,yb⟩ := gen.meets X kx B den
  obtain ⟨q,qe,cap⟩ := capture_iff_meets.mp ((read Y).mp yb).2
  exact ⟨q,qe,stable_capture C data side gen ky (sub q qe) cap⟩

theorem captured_parameter (data : a.Data I) (side : Side a I P R)
    (gen : Generic_d M P R P K) (kx : K X) (cap : Captures M X a.p) :
    Capture.captures (towerSupport M) (towerMember M) (unionK M K) a.p := by
  have hx := (side.carrier X).mp (gen.proper X kx).1
  have px := hx.2.1 _ (show a.p ∈ a.highNames by simp [Parameters.highNames])
  obtain ⟨v,U,_,un,_⟩ := data.towerData.carrier.refines.valid _ data.condition
  exact stable_capture C data.toRankData side gen kx v ((captures_iff un).mpr ⟨px,cap⟩)

end UltimateL.CoveringInternal
