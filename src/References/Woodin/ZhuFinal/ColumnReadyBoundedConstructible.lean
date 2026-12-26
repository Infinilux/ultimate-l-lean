import ColumnReadyCardinalInflation
import ColumnOrdinalRealZFC
import LowHCConstructibleFormula
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.RouteUniform
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 2400000

/-- For a transitive seed S generating a genuine ZFC inner model,
constructibility of any ambient κ-small hereditary object is exactly
a bounded search over the single envelope V of λ-small transitive
sets, for any larger true ambient cardinal λ. The seed and object
are literal members in the Ready certificate, not ordinal proxies. -/
theorem vp_bounded_constructible_read {w κ l S a C V : M.Domain}
    (hw : M.IsOmega w) (kc : M.IsInfiniteCardinal I w κ)
    (lc : M.IsCardinal I l) (kl : M.mem κ l) (wl : M.mem w l)
    (st : M.TransitiveSet S) (WC : (relativeModel Z S).Models ZFC)
    (ct : M.TransitiveSet C) (sc : M.mem S C) (ac : M.mem a C)
    (size : M.CardinalLessOrEqual I C κ)
    (envelope : ∀B,M.TransitiveSet B→M.CardinalLessOrEqual I B l→M.mem B V) :
    La_d S a ↔ ∃B,M.mem B V∧M.TransitiveSet B∧M.mem a B∧
      ∃sb : M.mem S B,GhReadyAt (M:=M) S B sb := by
  constructor
  · intro ha
    let W := relativeModel Z S
    let ZW := la_model_zf_l S Z st
    let K' := ZF.modelsKP ZW
    let J := kp_pair_l K'
    let e : FullMap W M := ⟨Subtype.val,(la_inner_l Z st).inj,(la_inner_l Z st).full⟩
    let s : W.Domain := ⟨S,la_seed_l S K₁⟩
    let x : W.Domain := ⟨a,ha⟩
    let l' : W.Domain := ⟨l,la_ordinal_l S K₁ st lc.1⟩
    let w' : W.Domain := ⟨w,la_ordinal_l S K₁ st (hw.isOrdinal K)⟩
    have hw' := la_omega_l S Z st hw
    have lc' := vp_cardinal_down Z WC e (l:=l') lc
    have wl' : W.mem w' l' := wl
    have inf : W.IsInfiniteCardinal J w' l' :=
      ⟨lc',ZF.exists_inclusionInjection ZW J (lc'.1.transitive.memberSubset wl')⟩
    obtain ⟨p,pair⟩ := KP.exists_pair K' s x
    obtain ⟨D,tc⟩ := ZF.tc_exists_l J ZW p
    have tcup := Tc_d.image_l (ZF.models_kpi_l ZW) K₁ e.map e.inj e.full tc
    have pairup := image_pair_l e.map e.full pair
    obtain ⟨Y,insert⟩ := KP.exists_insert K C (e.map p)
    have yt : M.TransitiveSet Y := by
      intro u uy v vu
      apply (insert v).mpr;apply Or.inl
      rcases (insert u).mp uy with uc|eq
      · exact ct u uc v vu
      · exact ((pairup v).mp (eq ▸ vu)).elim (fun eq=>eq ▸ sc) (fun eq=>eq ▸ ac)
    have ysize := ZF.infinite_insert_l I Z hw kc size insert
    have dy := tcup.2.2 Y yt ((insert (e.map p)).mpr (.inr rfl))
    obtain ⟨j,ji⟩ := ZF.exists_inclusionInjection Z I dy
    obtain ⟨k,ki⟩ := ysize
    have dsize := ZF.exists_compositionInjection Z I ji ki
    have dsmall := vp_small_cardinal_inflation Z WC e (l:=l') (C:=D) lc kl dsize
    have sd := tc.1 p tc.2.1 s ((pair s).mpr (.inl rfl))
    have ad := tc.1 p tc.2.1 x ((pair x).mpr (.inr rfl))
    have sT : W.TransitiveSet s := fun u us v vu=>st u.val us v.val vu
    have src : La_d s x := la_model_all_l Z st x
    obtain ⟨B,bt,small,ab,sb,rd⟩ :=
      (vp_small_constructible_ready_iff WC hw' inf sT tc.1 sd ad dsmall).mp src
    obtain ⟨h,hf⟩ := small
    have smallup := image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full hf
    have tB := image_transitive_l e.map e.full bt
    have bu := envelope (e.map B) tB ⟨e.map h,smallup⟩
    exact ⟨e.map B,bu,tB,e.mem.mpr ab,e.mem.mpr sb,gh_ready_at_full_image Z ZW e bt sb rd⟩
  · rintro ⟨B,_,bt,ab,sb,rd⟩
    obtain ⟨β,_,lev,_,_⟩ := gh_ready_limit Z bt sb rd
    exact ⟨β,B,lev,ab⟩

#print axioms vp_bounded_constructible_read
end UltimateL.RouteCol

