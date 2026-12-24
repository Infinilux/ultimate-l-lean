import UltimateL_WoodinGHSlidingRankAssign
import YesMetaZFC.SetTheory.InnerModel.Relative.PayoffModelMinimum

/-! A real Jensen recursion enclosure is witnessed by the original
bounded certificate, even when the middle hull is not transitive.
The finite agreement is only for the displayed six-parameter check. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal
open UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "K₁" => ZF.models_kpi_l Z

set_predicate GhSlidingJensenCheck / ghSlidingJensenCheck_m (W w D A F C₀) in M using Z.1 :=
  ⟪(∀ a ∈ W, ∀ b ∈ a, b ∈ W) ∧ ja_cert_sat_l(W,A,F,C₀) ∧ w ∈ A ∧ rd_entry0_sat_l(w,D,F)⟫

noncomputable def ghSlidingJensenEnclosureMatrix : Formula 1 6 :=
  ghSlidingJensenCheck_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)

theorem gh_sliding_jensen_enclosure_closed : ghSlidingJensenEnclosureMatrix.FreeClosed :=
  ghSlidingJensenCheck_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl

theorem gh_sliding_jensen_enclosure_delta : ghSlidingJensenEnclosureMatrix.IsDelta0 :=
  .conj (.forallMem _ (.forallMem _ (.mem ..)))
    (.conj (ja_cert_delta_l ..) (.conj (.mem ..) (rd_entry0_delta_l ..)))

noncomputable def ghSlidingJensenEnclosureQueries : Lr_family :=
  ghPureQueries ghSlidingJensenEnclosureMatrix gh_sliding_jensen_enclosure_closed

variable {S β U H T L : M.Domain}
variable {W w D A F C₀ W' w' D' A' F' C₀' : M.Domain}

include Z in
set_option maxHeartbeats 1600000 in
theorem gh_sliding_jensen_certificate_collapse
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (up : Ja_d S β U)
    (sU : M.mem S U) (sub : M.MemberSubset H U) (sH : M.mem S H)
    (cover : GhSlidingQueryCover S β U H ghSlidingJensenEnclosureQueries)
    (iso : Mc_iso_d H T L) (tt : M.TransitiveSet T) (sT : M.mem S T)
    (Wmap : Rd_entry_d W W' L) (wmap : Rd_entry_d w w' L) (Dmap : Rd_entry_d D D' L)
    (Amap : Rd_entry_d A A' L) (Fmap : Rd_entry_d F F' L) (Cmap : Rd_entry_d C₀ C₀' L)
    (trW : M.TransitiveSet W) (cert : Rc_cert_d ja_op_s (ja_env_l W) A F C₀)
    (hwA : M.mem w A) (entry : Rd_entry_d w D F) :
    M.TransitiveSet W' ∧ Rc_cert_d ja_op_s (ja_env_l W') A' F' C₀' ∧
      M.mem w' A' ∧ Rd_entry_d w' D' F' := by
  let hn : Nonempty {y // M.mem y H} := ⟨⟨S,sH⟩⟩
  let un : Nonempty {y // M.mem y U} := ⟨⟨S,sU⟩⟩
  let tn : Nonempty {y // M.mem y T} := ⟨⟨S,sT⟩⟩
  let inc := ghHullInc sub hn un
  let ρ : Env (rt_model_l H hn) 6 :=
    ⟨fun i => [⟨W,(iso.function.bound_l Wmap).1⟩,⟨w,(iso.function.bound_l wmap).1⟩,
      ⟨D,(iso.function.bound_l Dmap).1⟩,⟨A,(iso.function.bound_l Amap).1⟩,
      ⟨F,(iso.function.bound_l Fmap).1⟩,⟨C₀,(iso.function.bound_l Cmap).1⟩].get i,fun _ => ⟨S,sH⟩⟩
  let η : Env (rt_model_l T tn) 6 :=
    ⟨fun i => [⟨W',(iso.function.bound_l Wmap).2⟩,⟨w',(iso.function.bound_l wmap).2⟩,
      ⟨D',(iso.function.bound_l Dmap).2⟩,⟨A',(iso.function.bound_l Amap).2⟩,
      ⟨F',(iso.function.bound_l Fmap).2⟩,⟨C₀',(iso.function.bound_l Cmap).2⟩].get i,fun _ => ⟨S,sT⟩⟩
  have map : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val L :=
    Fin.cases Wmap (Fin.cases wmap (Fin.cases Dmap
      (Fin.cases Amap (Fin.cases Fmap (Fin.cases Cmap (fun i => i.elim0))))))
  let ρM := image_env_l Subtype.val (image_env_l inc ρ)
  let ηM := image_env_l Subtype.val η
  have readU : Formula.satisfies ρM ghSlidingJensenEnclosureMatrix ↔
      M.TransitiveSet W ∧ Rc_cert_d ja_op_s (ja_env_l W) A F C₀ ∧
        M.mem w A ∧ Rd_entry_d w D F :=
    ghSlidingJensenCheck_sat_l Z ρM (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
  have readT : Formula.satisfies ηM ghSlidingJensenEnclosureMatrix ↔
      M.TransitiveSet W' ∧ Rc_cert_d ja_op_s (ja_env_l W') A' F' C₀' ∧
        M.mem w' A' ∧ Rd_entry_d w' D' F' :=
    ghSlidingJensenCheck_sat_l Z ηM (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
  have tu := ja_transitive_l S K₁ trS up.2
  have hU := (rt_model_delta_l tu un gh_sliding_jensen_enclosure_delta (image_env_l inc ρ)).mpr
    (readU.mpr ⟨trW,cert,hwA,entry⟩)
  have hH := (gh_sliding_delta_agreement Z lim trS up sU sub sH ghSlidingJensenEnclosureMatrix
    gh_sliding_jensen_enclosure_closed gh_sliding_jensen_enclosure_delta cover ρ).mpr hU
  have hT := (iso.toMc_map_d.formula_l hn tn ghSlidingJensenEnclosureMatrix
    gh_sliding_jensen_enclosure_closed ρ η map).mp hH
  exact readT.mp ((rt_model_delta_l tt tn gh_sliding_jensen_enclosure_delta η).mp hT)

include Z in
theorem gh_sliding_jensen_enclosure_collapse
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (up : Ja_d S β U)
    (sU : M.mem S U) (sub : M.MemberSubset H U) (sH : M.mem S H)
    (cover : GhSlidingQueryCover S β U H ghSlidingJensenEnclosureQueries)
    (iso : Mc_iso_d H T L) (tt : M.TransitiveSet T) (sT : M.mem S T)
    (Wmap : Rd_entry_d W W' L) (wmap : Rd_entry_d w w' L) (Dmap : Rd_entry_d D D' L)
    (Amap : Rd_entry_d A A' L) (Fmap : Rd_entry_d F F' L) (Cmap : Rd_entry_d C₀ C₀' L)
    (trW : M.TransitiveSet W) (cert : Rc_cert_d ja_op_s (ja_env_l W) A F C₀)
    (hwA : M.mem w A) (entry : Rd_entry_d w D F) (hw' : M.IsOmega w') :
    M.TransitiveSet W' ∧ Ja_d W' w' D' ∧ M.TransitiveSet D' ∧ Rd_closed_d D' := by
  obtain ⟨tw,proof,_,edge⟩ := gh_sliding_jensen_certificate_collapse Z lim trS up sU sub sH
    cover iso tt sT Wmap wmap Dmap Amap Fmap Cmap trW cert hwA entry
  have lev : Ja_d W' w' D' :=
    ⟨hw'.isOrdinal K,(rc_value_sat_l Z.1 ja_op_s (ja_env_l W') w' D').mpr (proof.value_l edge)⟩
  exact ⟨tw,lev,ja_transitive_l W' K₁ tw lev.2,plain_jensen_limit_rud Z (hw'.isLimitOrdinal K) lev⟩

#print axioms gh_sliding_jensen_enclosure_delta
#print axioms gh_sliding_jensen_certificate_collapse
#print axioms gh_sliding_jensen_enclosure_collapse
end UltimateL.Intro.RankMarker
