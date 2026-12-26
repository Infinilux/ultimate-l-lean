import UBDerivedPrikryWoodinCapture
import UBRelativeFirstHartogsConstant
import ColumnVpHODInvariant
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2200000

noncomputable def vp_hod_woodin_at_m {n} (p a : Term n) : Formula 1 n :=
  .conj (Formula.isOrdinal a) (ha_rel_m false (woodin0_m kpair_convention_l) p (fun _=>a))

theorem vp_hod_woodin_at_closed {n} (p a : Term n) (pc:p.freeSupport=[]) (ac:a.freeSupport=[]) :
    (vp_hod_woodin_at_m p a).FreeClosed :=
  ⟨Formula.isOrdinal_freeClosed _ ac,ha_rel_closed_l false _ woodin0_closed_l _ _ pc (fun _=>ac)⟩

theorem vp_hod_woodin_at_read {n} (ρ : Env M n) (p a : Term n) :
    Formula.satisfies ρ (vp_hod_woodin_at_m p a) ↔
      ∃ δ : (hb_model_l Z (p.eval ρ)).Domain,δ.val=a.eval ρ∧
        Woodin_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z (p.eval ρ)))) δ := by
  let O := p.eval ρ
  let W := hb_model_l Z O
  let ZW := hb_model_zf_l Z O
  let JW := kp_pair_l (ZF.modelsKP ZW)
  let e : FullMap W M := ⟨Subtype.val,fun _ _ eq=>Subtype.ext eq,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  simp only [vp_hod_woodin_at_m,Formula.satisfies_conj_iff,Formula.satisfies_isOrdinal_iff]
  constructor
  · rintro ⟨o,truth⟩
    let δ : W.Domain := ⟨a.eval ρ,ha_ordinal_l Z false O o⟩
    let η : Env W 1 := ⟨fun _=>δ,fun _=>δ⟩
    have val := (ha_rel_sat_l Z false O (woodin0_m kpair_convention_l) woodin0_closed_l η ρ p
      (fun _=>a) rfl (fun _=>rfl)).mp truth
    exact ⟨δ,rfl,(woodin0_read_l JW ZW.1 _).mp val⟩
  · rintro ⟨δ,eq,wd⟩
    let η : Env W 1 := ⟨fun _=>δ,fun _=>δ⟩
    have wd0 := wd
    obtain ⟨_,_,_,_,reg,_,_,_⟩ := wd0
    exact ⟨eq ▸ (KP.kp_ord_image_l (ZF.modelsKP ZW) K e.map e.inj e.full).mp reg.isCardinal.1,
      (ha_rel_sat_l Z false O (woodin0_m kpair_convention_l) woodin0_closed_l η ρ p
        (fun _=>a) rfl (fun _=>eq.symm)).mpr ((woodin0_read_l JW ZW.1 _).mpr wd)⟩

set_predicate VpStemClockCore / vpStemClockCore_m (S w G s a p t d h) in M using J,Z.1 :=
  ⟪kpair0_sat_l(p,S,s)∧fseq_end_sat_l(w,s,t,d)∧rd_entry0_sat_l(d,h,G)∧h∈a⟫

noncomputable def vp_stem_clock_good_m {n} (S w G s a : Term n) : Formula 1 n :=
  .existsE (.existsE (.existsE (.existsE (.conj
    (vpStemClockCore_m S.weaken.weaken.weaken.weaken w.weaken.weaken.weaken.weaken
      G.weaken.weaken.weaken.weaken s.weaken.weaken.weaken.weaken a.weaken.weaken.weaken.weaken
      (.bound 3) (.bound 2) (.bound 1) .newest)
    (vp_hod_woodin_at_m (.bound 3) a.weaken.weaken.weaken.weaken)))))

theorem vp_stem_clock_good_closed {n} (S w G s a : Term n)
    (Sc:S.freeSupport=[]) (wc:w.freeSupport=[]) (Gc:G.freeSupport=[]) (sc:s.freeSupport=[]) (ac:a.freeSupport=[]) :
    (vp_stem_clock_good_m S w G s a).FreeClosed := by
  exact ⟨vpStemClockCore_m_freeClosed _ _ _ _ _ _ _ _ _ (by simpa using Sc) (by simpa using wc)
    (by simpa using Gc) (by simpa using sc) (by simpa using ac) rfl rfl rfl rfl,
    vp_hod_woodin_at_closed _ _ rfl (by simpa using ac)⟩

def VpStemClockGood (S w G s a : M.Domain) : Prop :=
  ∃ p t d h,VpStemClockCore Z S w G s a p t d h∧
    ∃ δ : (hb_model_l Z p).Domain,δ.val=a∧Woodin_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z p))) δ

theorem vp_stem_clock_good_read {n} (ρ : Env M n) (S w G s a : Term n) :
    Formula.satisfies ρ (vp_stem_clock_good_m S w G s a) ↔
      VpStemClockGood Z (S.eval ρ) (w.eval ρ) (G.eval ρ) (s.eval ρ) (a.eval ρ) := by
  simp only [vp_stem_clock_good_m,VpStemClockGood,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    vpStemClockCore_sat_l Z, vp_hod_woodin_at_read Z,Definitional.Term.eval_weaken]
  rfl

#print axioms vp_hod_woodin_at_read
#print axioms vp_stem_clock_good_read
end UltimateL.HODSeat.RelativeDegree.Vopenka
