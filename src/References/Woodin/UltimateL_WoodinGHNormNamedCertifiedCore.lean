import UltimateL_WoodinGHNormNamedRealSet
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhNormCertifiedCore / ghNormCertifiedCore_m (R B P S β D t A F W) in M using Z, J, K, Z.1 :=
  ⟪(∀ u ∈ B, u ∈ R) ∧ (∀ Y ∈ P, ∀ u ∈ Y, u ∈ R) ∧ GhNormFlatSeed(R,P,S) ∧
    KP.ord0_sat_l(β) ∧ KP.ord0_sat_l(t) ∧ t ∈ D ∧ (∀ u ∈ R, u ∈ D) ∧
    ja_cert_sat_l(S,A,F,W) ∧ β ∈ A ∧ rd_entry0_sat_l(β,D,F)⟫

theorem gh_norm_core_delta {n} (r b p s j d t a f l : Term n) :
    (ghNormCertifiedCore_m r b p s j d t a f l).IsDelta0 :=
  .conj (.forallMem _ (.mem ..)) (.conj (.forallMem _ (.forallMem _ (.mem ..)))
    (.conj (gh_norm_flat_seed_delta ..) (.conj (KP.ord0_delta_l _) (.conj (KP.ord0_delta_l _)
    (.conj (.mem ..) (.conj (.forallMem _ (.mem ..)) (.conj (ja_cert_delta_l ..)
      (.conj (.mem ..) (rd_entry0_delta_l ..)))))))))

noncomputable def ghNormCoreFormula : Formula 1 10 :=
  ghNormCertifiedCore_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)

theorem gh_norm_core_closed : ghNormCoreFormula.FreeClosed := ghNormCertifiedCore_m_freeClosed _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

noncomputable def ghNormChartCoreAt {m} (f g : Fin m) (names : Fin 10 → Fin m) : Rt_form_m m :=
  gh_real_raw_t ghNormCoreFormula gh_norm_core_closed f g names

/-- Interpret a fixed finite test on the same raw chart; its true frame
depends only on the actual objects at its names, including the four-place
native Jensen recursion certificate. -/
theorem gh_norm_chart_core_at {m} {w R f g T L G : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (base : GhNormChartBase (M:=M) w R f g T L G)
    (p q : Fin m) (ns : Fin 10 → Fin m) (v : Fin m → M.Domain) (values : Fin 10 → M.Domain)
    (fp : v p=f) (gq : v q=g) (vr : ∀ i, M.mem (v (ns i)) R)
    (rd : ∀ i, Rd_entry_d (v (ns i)) (values i) G) :
    Rt_truth_d L R (ghNormChartCoreAt p q ns) v ↔
      GhNormCertifiedCore (M:=M) (values 0) (values 1) (values 2) (values 3) (values 4)
        (values 5) (values 6) (values 7) (values 8) (values 9) := by
  let ρ : Env M 10 := ⟨values,fun _ => T⟩
  exact ((gh_norm_raw_interprets Z real idx base).evaluates ghNormCoreFormula gh_norm_core_closed
    (gh_norm_core_delta ..) p q ns v ρ fp gq vr rd).trans (ghNormCertifiedCore_sat_l Z ρ ..)

/-- A parsed native Jensen recursion is required, rather than assuming
Ja_d or trusting its truth in a non-elementary hull. -/
theorem gh_norm_chart_core_frame {w R I H B P S β D t A F W : M.Domain} (real : Baire_d J w R)
    (hs : M.MemberSubset H R) (p : GhNormSeedDownset Z R I B P)
    (c : GhNormCertifiedCore (M:=M) R B P S β D t A F W) :
    GhNormGenuineFrame Z R I H B P S β D t := by
  obtain ⟨br,sub,flat,ob,ot,td,all,cert,_,entry⟩ := c
  have seed := (gh_norm_flat_seed_exact Z real sub).mp flat
  exact ⟨hs,br,p,seed,⟨ob,(rc_value_sat_l Z.1 ja_op_s (ja_env_l S) β D).mpr (cert.value_l entry)⟩,ot,td,all⟩

/-- Unpack a passing packet into one finite list of genuinely named objects.
In particular the original Wadge generator is not silently inserted in a
free real slot: it is already a member of its own signed cone. -/
theorem gh_norm_raw_core_witnesses {b : Basis M} {R x f g H B β t : M.Domain}
    (bs : b.Valid Z R) (eval : Rt_form_m 4)
    (raw : GhNormActualRaw Z eval b.w R b.T x f g H B β t) :
    ∃ T L G P S D A F W, GhNormChartBase (M:=M) b.w R f g T L G ∧
      GhNormChartTags (M:=M) b.w R f g H L G D t ∧
      GhNormSeedDownset Z R b.T B P ∧
      GhNormCertifiedCore (M:=M) R B P S β D t A F W ∧
      ∀ i : Fin 10, M.mem ([R,B,P,S,β,D,t,A,F,W].get i) T := by
  obtain ⟨_,P,S,D,T,L,G,frame,base,tags,st,βt,A,at',F,ft,W,wt,cert,ba,entry⟩ := raw
  obtain ⟨_,br,down,⟨p,pair,tc⟩,ja,ot,td,all⟩ := frame
  have ptr := tc.1 p tc.2.1 P ((pair P).mpr (.inl rfl))
  have rt := tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))
  have tr := base.2.1
  have ps := tr S st P ptr
  have bb := (gh_signed_iff_either_reduces Z bs.reals bs.finite br (B:=B)).mpr (.inl (reduces_refl Z bs.reals))
  have bt := tr P ps B ((down B).mpr ⟨br,bb⟩)
  have fam Y (yP : M.mem Y P) := ((down Y).mp yP).1
  have flat := (gh_norm_flat_seed_exact Z bs.reals fam).mpr ⟨p,pair,tc⟩
  obtain ⟨_,_,Q,wc,_⟩ := show GhNormChartBase (M:=M) b.w R f g T L G from base
  obtain ⟨a,_,d,_,_,_,_,ae,de,_⟩ := show GhNormChartTags (M:=M) b.w R f g H L G D t from tags
  refine ⟨T,L,G,P,S,D,A,F,W,base,tags,down,⟨br,fam,flat,ja.1,ot,td,all,cert,ba,entry⟩,?_⟩
  exact Fin.cases (tr S st R rt) (Fin.cases bt (Fin.cases ps (Fin.cases st (Fin.cases βt
    (Fin.cases (wc.function.bound_l de).2 (Fin.cases (wc.function.bound_l ae).2
      (Fin.cases at' (Fin.cases ft (Fin.cases wt (fun j=>j.elim0))))))))))

#print axioms gh_norm_chart_core_at
#print axioms gh_norm_raw_core_witnesses
end UltimateL.Intro.RankMarker