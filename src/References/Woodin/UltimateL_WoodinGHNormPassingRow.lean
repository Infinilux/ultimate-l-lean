import UltimateL_WoodinGHNormIntrinsicPacket
import UltimateL_WoodinGHNormConcreteParser

/-! The unchanged fixed test and its global signed-Wadge minimum are
decidable by a real template on a genuine packed certificate. No real
reduction is substituted for an arbitrary set without the signed-code
completeness theorem. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
attribute [local irreducible] gh_real_edge_t ghTablePair

private noncomputable def passOr {k} (a b : Rt_form_m k) : Rt_form_m k :=
  .neg (.conj (.neg a) (.neg b))

private theorem passOr_truth {k} {R O : M.Domain} (a b : Rt_form_m k) (v : Fin k → M.Domain) :
    Rt_truth_d O R (passOr a b) v ↔ Rt_truth_d O R a v ∨ Rt_truth_d O R b v :=
  ⟨fun h => (Classical.em (Rt_truth_d O R a v)).elim Or.inl
    (fun na => .inr (Classical.byContradiction fun nb => h ⟨na,nb⟩)),
    fun h ⟨na,nb⟩ => h.elim na nb⟩

private noncomputable def passMain {n k} (φ : Rt_form_m n) (a : Fin n → Fin k)
    (p q : Fin k) : Rt_form_m k :=
  gh_rt_decode_m gh_real_edge_t φ a (fun i => [p,p,q].get i)

set_option maxHeartbeats 1500000 in
private theorem passMain_truth {w R f g A H O : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (hR : M.MemberSubset H R) (aR : M.MemberSubset A R) (tag : GhNormTwoLanes w R f g H A O)
    {n k} (φ : Rt_form_m n) (a : Fin n → Fin k) (p q : Fin k) (v : Fin k → M.Domain)
    (vf : v p = f) (vg : v q = g) (av : ∀ i, M.mem (v (a i)) R) :
    Rt_truth_d O R (passMain φ a p q) v ↔ Rt_truth_d H R φ (v ∘ a) := by
  let args : Fin 3 → Fin k := fun i => [p,p,q].get i
  have eq : v ∘ args = fun i : Fin 3 => [f,f,g].get i :=
    funext (Fin.cases vf (Fin.cases vf (Fin.cases vg (fun i => i.elim0))))
  have read (z : M.Domain) (zr : M.mem z R) :
      M.mem z H ↔ Rt_truth_d O R gh_real_edge_t (Fin.cases z (v ∘ args)) := by
    have e : (Fin.cases z (v ∘ args) : Fin 4 → M.Domain) = (fun i => [z,f,f,g].get i) := by
      rw [eq]
      exact funext (Fin.cases rfl (fun _ => rfl))
    rw [e]
    exact (gh_norm_lanes_read Z real idx hR aR tag).1 z zr
  unfold passMain
  exact gh_rt_decode_truth gh_real_edge_t φ a args v read av

/-- Read one literal row of the original certificate H. The first and
second displayed parameters are its row and column, not chosen sets. -/
private noncomputable def passRowBit {k} (eval : Rt_form_m 4)
    (a : Fin 3 → Fin k) (r z p q : Fin k) : Rt_form_m k :=
  .existsR (.conj (ghNormPairAt r.succ z.succ p.succ q.succ 0)
    (passMain eval (Fin.cases 0 (Fin.succ ∘ a)) p.succ q.succ))

set_option maxHeartbeats 1500000 in
private theorem passRowBit_truth {w R f g A H O : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (hR : M.MemberSubset H R) (aR : M.MemberSubset A R) (tag : GhNormTwoLanes w R f g H A O)
    {k} (eval : Rt_form_m 4) (a : Fin 3 → Fin k) (r z p q : Fin k) (v : Fin k → M.Domain)
    (vf : v p = f) (vg : v q = g) (vr : ∀ i, M.mem (v i) R) :
    Rt_truth_d O R (passRowBit eval a r z p q) v ↔
      ∃ c, M.mem c R ∧ GhCodePair w f g (v r) (v z) c ∧
        Rt_truth_d H R eval (Fin.cases c (v ∘ a)) := by
  change (∃ c, M.mem c R ∧ _) ↔ _
  refine exists_congr fun c => and_congr_right fun cr => ?_
  let s : Fin (k+1) → M.Domain := Fin.cases c v
  have sr : ∀ i, M.mem (s i) R := Fin.cases cr vr
  have sf : s p.succ=f := vf
  have sg : s q.succ=g := vg
  have si : Kc_index_d J w (s p.succ) (s q.succ) := sf.symm ▸ sg.symm ▸ idx
  have args : s ∘ Fin.cases 0 (Fin.succ ∘ a) = Fin.cases c (v ∘ a) :=
    funext (Fin.cases rfl (fun _ => rfl))
  have hit := passMain_truth Z real idx hR aR tag eval
    (Fin.cases 0 (Fin.succ ∘ a)) p.succ q.succ s sf sg (fun i => sr _)
  rw [args] at hit
  have pair := gh_norm_pair_at_truth (O:=O) Z real s r.succ z.succ p.succ q.succ 0 si sr
  change (Rt_truth_d O R (ghNormPairAt r.succ z.succ p.succ q.succ 0) s ∧ _) ↔ _
  exact and_congr (by simpa only [sf,sg,s,Fin.cases_succ,Fin.cases_zero] using pair) hit

/-- A query against packed E. On the f lane read the chosen row of H,
and on the g lane keep the same arithmetic diagram. -/
private noncomputable def passPackedRow {k} (eval : Rt_form_m 4)
    (a : Fin 3 → Fin k) (p q : Fin k) : Rt_form_m (k+2) :=
  .existsR (passOr
    (.conj (ghNormPairAt 0 p.succ.succ.succ p.succ.succ.succ q.succ.succ.succ 1)
      (passRowBit eval (fun i => (a i).succ.succ.succ)
        2 0 p.succ.succ.succ q.succ.succ.succ))
    (.conj (ghNormPairAt 0 q.succ.succ.succ p.succ.succ.succ q.succ.succ.succ 1)
      (ghNormLaneAt 0 q.succ.succ.succ p.succ.succ.succ q.succ.succ.succ)))

private theorem passPackedRow_truth {w R f g A H O E P r z : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (hR : M.MemberSubset H R) (aR : M.MemberSubset A R) (er : M.MemberSubset E R)
    (tag : GhNormTwoLanes w R f g H A O) (tag' : GhNormTwoLanes w R f g E A P)
    (rr : M.mem r R) (zr : M.mem z R)
    {k} (eval : Rt_form_m 4) (a : Fin 3 → Fin k) (p q : Fin k) (v : Fin k → M.Domain)
    (vf : v p = f) (vg : v q = g) (vr : ∀ i, M.mem (v i) R)
    (row : ∀ u, M.mem u R → (M.mem u E ↔ ∃ c, M.mem c R ∧
      GhCodePair w f g r u c ∧ Rt_truth_d H R eval (Fin.cases c (v ∘ a)))) :
    M.mem z P ↔ Rt_truth_d O R (passPackedRow eval a p q) (Fin.cases z (Fin.cases r v)) := by
  have bit (u : M.Domain) (ur : M.mem u R) :
      let s : Fin (k+3) → M.Domain := Fin.cases u (Fin.cases z (Fin.cases r v))
      Rt_truth_d O R (passOr
        (.conj (ghNormPairAt 0 p.succ.succ.succ p.succ.succ.succ q.succ.succ.succ 1)
          (passRowBit eval (fun i => (a i).succ.succ.succ) 2 0 p.succ.succ.succ q.succ.succ.succ))
        (.conj (ghNormPairAt 0 q.succ.succ.succ p.succ.succ.succ q.succ.succ.succ 1)
          (ghNormLaneAt 0 q.succ.succ.succ p.succ.succ.succ q.succ.succ.succ))) s ↔
        (GhCodePair w f g u f z ∧ M.mem u E) ∨ (GhCodePair w f g u g z ∧ M.mem u A) := by
    let s : Fin (k+3) → M.Domain := Fin.cases u (Fin.cases z (Fin.cases r v))
    let p' := p.succ.succ.succ
    let q' := q.succ.succ.succ
    have sr : ∀ i, M.mem (s i) R := Fin.cases ur (Fin.cases zr (Fin.cases rr vr))
    have sf : s p'=f := vf
    have sg : s q'=g := vg
    have si : Kc_index_d J w (s p') (s q') := sf.symm ▸ sg.symm ▸ idx
    have sa : s ∘ (fun i : Fin 3 => (a i).succ.succ.succ) = v ∘ a := funext (fun _ => rfl)
    have s0 : s 0=u := rfl
    have s1 : s 1=z := rfl
    have s2 : s 2=r := rfl
    have qf := gh_norm_pair_at_truth (O:=O) Z real s 0 p' p' q' 1 si sr
    have qg := gh_norm_pair_at_truth (O:=O) Z real s 0 q' p' q' 1 si sr
    have rb := passRowBit_truth Z real idx hR aR tag eval
      (fun i => (a i).succ.succ.succ) 2 0 p' q' s sf sg sr
    have ab := (gh_norm_lanes_read_at Z real idx hR aR tag 0 p' q' s sf sg (sr 0)).2
    change Rt_truth_d O R (passOr _ _) s ↔ _
    have rb' : Rt_truth_d O R (passRowBit eval (fun i => (a i).succ.succ.succ) 2 0 p' q') s ↔
        ∃ c, M.mem c R ∧ GhCodePair w f g r u c ∧ Rt_truth_d H R eval (Fin.cases c (v ∘ a)) := by
      simpa only [s0,s2,sa] using rb
    exact (passOr_truth _ _ s).trans (or_congr
      (and_congr (by simpa only [sf,sg,s0,s1] using qf) (rb'.trans (row u ur).symm))
      (and_congr (by simpa only [sf,sg,s0,s1] using qg) (s0 ▸ ab.symm)))
  change M.mem z P ↔ ∃ u, M.mem u R ∧ _
  constructor
  · intro zp
    rcases ((tag' z).mp zp).2 with ⟨u,ue,pair⟩ | ⟨u,ua,pair⟩
    · have ur := er u ue
      exact ⟨u,ur,(bit u ur).mpr (.inl ⟨pair,ue⟩)⟩
    · have ur := aR u ua
      exact ⟨u,ur,(bit u ur).mpr (.inr ⟨pair,ua⟩)⟩
  · rintro ⟨u,ur,hit⟩
    rcases (bit u ur).mp hit with ⟨pair,ue⟩ | ⟨pair,ua⟩
    · exact (tag' z).mpr ⟨zr,.inl ⟨u,ue,pair⟩⟩
    · exact (tag' z).mpr ⟨zr,.inr ⟨u,ua,pair⟩⟩

private theorem pass_signed_total {b : Basis M} {R E Y : M.Domain}
    (bs : b.Valid Z R) (ad : AD_d J) (er : M.MemberSubset E R) (yr : M.MemberSubset Y R) :
    GhSignedReducible Z R b.T E Y ∨ GhSignedReducible Z R b.T Y E := by
  obtain ⟨C,cm⟩ := cm_exists_l K R E
  rcases unary_wadge_semilinearity_of_ad Z bs.reals ad E Y C er yr cm with ye | cy
  · exact .inr ((gh_signed_iff_either_reduces Z bs.reals bs.finite yr).mpr (.inl ye))
  · obtain ⟨h,cont,read⟩ := cy
    refine .inl ((gh_signed_iff_either_reduces Z bs.reals bs.finite er).mpr (.inr ⟨h,cont,?_⟩))
    intro x xr y yr xy
    exact ⟨fun xe yy => ((cm x).mp ((read x xr y yr xy).mpr yy)).2 xe,
      fun ny => Classical.byContradiction (fun nx =>
        ny ((read x xr y yr xy).mp ((cm x).mpr ⟨xr,nx⟩)))⟩

private noncomputable def passGoal {k} (a : Fin 3 → Fin k) (p q : Fin k) : Rt_form_m k :=
  passMain (ghTraceReal decode decode_closed) a p q

/-- All tests on E are interpreted by substitution in the original row
oracle. The arithmetic-lane names in the caller's environment are handled
by the surrounding parser; no E, reduction or auxiliary set is free here. -/
noncomputable def ghNormPassingRow_t {k} (eval : Rt_form_m 4)
    (a : Fin 3 → Fin k) (p q : Fin k) (ok : Rt_form_m (k+1))
    (ask : Rt_form_m (k+2)) : Rt_form_m k :=
  let goal := passGoal a p q
  .existsR (gh_rt_decode_m (passPackedRow eval a p q)
    (.conj goal (ghNormMainCheck goal ok ask)) Fin.succ id)

private theorem pass_goal_truth {b : Basis M} {R f g A Y : M.Domain}
    (bs : b.Valid Z R) (idx : Kc_index_d J b.w f g)
    (aR : M.MemberSubset A R) (yR : M.MemberSubset Y R)
    {k} (a : Fin 3 → Fin k) (p q : Fin k) (v : Fin k → M.Domain)
    (vf : v p=f) (vg : v q=g) (vr : ∀ i, M.mem (v i) R)
    (slots : v ∘ a = fun i => [v (a 0),f,g].get i) :
    Rt_truth_d (ghNormPackedLanes Z b.w R f g A Y) R (passGoal a p q) v ↔
      GhFixedGoal (v (a 0)) f g Y R := by
  have hit := passMain_truth Z bs.reals idx yR aR (gh_norm_packed_lanes_law Z b.w R f g A Y)
    (ghTraceReal decode decode_closed) a p q v vf vg (fun i => vr (a i))
  rw [slots] at hit
  exact hit

/-- The exact real formula tests a genuinely globally minimal passing
row. Semilinearity converts its local no-better-real-pullback check to
global minimality against every actual passing set of reals. -/
theorem gh_norm_passing_row_exact {b : Basis M} {R f g A H : M.Domain}
    (bs : b.Valid Z R) (idx : Kc_index_d J b.w f g) (ad : AD_d J)
    (hR : M.MemberSubset H R) (aR : M.MemberSubset A R)
    {k} (eval : Rt_form_m 4) (a : Fin 3 → Fin k) (p q : Fin k) (v : Fin k → M.Domain)
    (vf : v p=f) (vg : v q=g) (vr : ∀ i, M.mem (v i) R)
    (slots : v ∘ a = fun i => [v (a 0),f,g].get i)
    {ok : Rt_form_m (k+1)} {ask : Rt_form_m (k+2)}
    (parser : GhNormConeTemplate (b:=b) R f g (ghNormPackedLanes Z b.w R f g A) v ok ask) :
    Rt_truth_d (ghNormPackedLanes Z b.w R f g A H) R (ghNormPassingRow_t eval a p q ok ask) v ↔
      GhNormAdmittedPass Z eval b.w R b.T (v (a 0)) f g H := by
  let X := v (a 0)
  let pack := ghNormPackedLanes Z b.w R f g A
  let goal := passGoal a p q
  have subLeft (r E : M.Domain) (rr : M.mem r R) (er : M.MemberSubset E R)
      (row : ∀ z, M.mem z R → (M.mem z E ↔ ∃ c, M.mem c R ∧ GhCodePair b.w f g r z c ∧
         GhRTFour eval H R c X f g)) :
      Rt_truth_d (pack H) R
        (gh_rt_decode_m (passPackedRow eval a p q) (.conj goal (ghNormMainCheck goal ok ask)) Fin.succ id)
        (Fin.cases r v) ↔ GhFixedGoal X f g E R ∧
          ∀ Y, M.MemberSubset Y R → GhFixedGoal X f g Y R → GhSignedReducible Z R b.T E Y := by
    have row' (z : M.Domain) (zr : M.mem z R) :
        M.mem z (pack E) ↔
          Rt_truth_d (pack H) R (passPackedRow eval a p q) (Fin.cases z (Fin.cases r v)) := by
      apply passPackedRow_truth Z bs.reals idx hR aR er (gh_norm_packed_lanes_law Z b.w R f g A H)
        (gh_norm_packed_lanes_law Z b.w R f g A E) rr zr eval a p q v vf vg vr
      intro u ur
      refine (row u ur).trans (exists_congr fun c => and_congr_right fun cr =>
        and_congr_right fun cp => ?_)
      change Rt_truth_d H R eval (fun i => [c,X,f,g].get i) ↔ _
      rw [slots]
      exact Iff.of_eq (congrArg (Rt_truth_d H R eval) (funext (Fin.cases rfl (fun _ => rfl))))
    let s : Fin (k+1) → M.Domain := Fin.cases r v
    have es : s ∘ Fin.succ = v := rfl
    have ei : s ∘ id = s := rfl
    have decode' := gh_rt_decode_truth (passPackedRow eval a p q) (.conj goal (ghNormMainCheck goal ok ask))
      Fin.succ id s (fun z zr => by simpa only [ei] using row' z zr) (fun i => vr i)
    rw [es] at decode'
    refine decode'.trans (and_congr (pass_goal_truth Z bs idx aR er a p q v vf vg vr slots) ?_)
    refine (gh_norm_main_check_exact Z bs idx parser er vr goal).trans ⟨?_,?_⟩
    · intro m Y yr good
      rcases pass_signed_total Z bs ad er yr with ey | ye
      · exact ey
      · exact m Y ((pass_goal_truth Z bs idx aR yr a p q v vf vg vr slots).mpr good) ye
    · intro m Y test ye
      obtain ⟨code,hit⟩ := gh_norm_signed_code_cell_complete Z bs idx ye
      have yr := gh_norm_signed_cell_subset hit
      exact m Y yr ((pass_goal_truth Z bs idx aR yr a p q v vf vg vr slots).mp test)
  constructor
  · rintro ⟨r,rr,hit⟩
    let w := b.w
    obtainₛ E, law := ⟪z ∈ R | ∃ c ∈ R, GhCodePair(w,f,g,r,z,c) ∧ ghRTFour_sat_l[eval] (H,R,c,X,f,g)⟫ using J
    have er : M.MemberSubset E R := fun z ze => ((law z).mp ze).1
    have row : ∀ z, M.mem z R → (M.mem z E ↔ ∃ c, M.mem c R ∧
        GhCodePair b.w f g r z c ∧ GhRTFour eval H R c X f g) :=
      fun z zr => (law z).trans (and_iff_right zr)
    obtain ⟨pass,least⟩ := (subLeft r E rr er row).mp hit
    exact ⟨r,rr,E,er,row,pass,least⟩
  · rintro ⟨r,rr,E,er,row,pass,least⟩
    exact ⟨r,rr,(subLeft r E rr er row).mpr ⟨pass,least⟩⟩

/-- Concrete executable parser at the original geometry. Only the names
of the fixed arithmetic fields are retained in the local environment;
the certifier will bind them around the same H rather than choosing E. -/
theorem gh_norm_concrete_passing_row_exact {b : Basis M} {R f g T A G H : M.Domain}
    (bs : b.Valid Z R) (idx : Kc_index_d J b.w f g) (ad : AD_d J)
    (hR : M.MemberSubset H R) (arith : GhNormArithmeticDiagram Z b b.w R f g T A G)
    {k} (eval : Rt_form_m 4) (a : Fin 3 → Fin k) (p q : Fin k) (u : Fin 7 → Fin k)
    (v : Fin k → M.Domain) (vf : v p=f) (vg : v q=g) (vr : ∀ i, M.mem (v i) R)
    (slots : v ∘ a = fun i => [v (a 0),f,g].get i)
    (names : ∀ i, Rd_entry_d (v (u i)) (ghNormArithmeticValues b R i) G) :
    Rt_truth_d (ghNormPackedLanes Z b.w R f g A H) R
      (ghNormPassingRow_t eval a p q (ghNormSignedGood_t p q u) (ghNormSignedAsk_t p q u)) v ↔
      GhNormCertPassingRow Z b.w R b.T (v (a 0)) f g eval H :=
  (gh_norm_passing_row_exact Z bs idx ad hR arith.chart.sub eval a p q v vf vg vr slots
    (gh_norm_concrete_cone_template Z arith bs.reals idx p q u v vf vg vr names)).trans
    (gh_norm_admitted_pass_iff Z eval b.w R b.T (v (a 0)) f g H)

#print axioms gh_norm_passing_row_exact
#print axioms gh_norm_concrete_passing_row_exact
end UltimateL.Intro.RankMarker
