import UltimateL_WoodinGHNormArithmeticLanes

/-! Concrete real-template interpretation of signed continuous
pullbacks. The helper sorts are fixed to the actual arithmetic
diagram; only the main lane changes when asking a pullback question. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax
open UltimateL.Sealing UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private noncomputable def ghNormOr {k} (p q : Rt_form_m k) : Rt_form_m k :=
  .neg (.conj (.neg p) (.neg q))

private theorem gh_norm_or_eval {k} {R O : M.Domain} (p q : Rt_form_m k) (v : Fin k → M.Domain) :
    Rt_truth_d O R (ghNormOr p q) v ↔ Rt_truth_d O R p v ∨ Rt_truth_d O R q v :=
  ⟨fun h => (Classical.em (Rt_truth_d O R p v)).elim Or.inl
    (fun np => .inr (Classical.byContradiction fun nq => h ⟨np,nq⟩)),
    fun h ⟨np,nq⟩ => h.elim np nq⟩

private def plus3 {k} (i : Fin k) : Fin (k+3) := i.succ.succ.succ
private def plus6 {k} (i : Fin k) : Fin (k+6) := i.succ.succ.succ.succ.succ.succ

private noncomputable def ghNormSignedGoodBody_t {k}
    (p q : Fin k) (u : Fin 7 → Fin k) : Rt_form_m (k+3) :=
  .conj (ghNormPairAt 1 0 (plus3 p) (plus3 q) 2)
    (ghNormReadHelper (ghNormGoodLiteral_t 1 (plus3 p) (plus3 q) (plus3 ∘ u)) id (plus3 p) (plus3 q))

/-- The additional real input is a code pairing the unsigned map
code and the sign real. Its validity is genuinely continuous. -/
noncomputable def ghNormSignedGood_t {k}
    (p q : Fin k) (u : Fin 7 → Fin k) : Rt_form_m (k+1) :=
  .existsR (.existsR (ghNormSignedGoodBody_t p q u))

private noncomputable def ghNormSignedQueryBody_t {k}
    (p q : Fin k) (u : Fin 7 → Fin k) : Rt_form_m (k+6) :=
  let f := plus6 p
  let g := plus6 q
  .conj (ghNormPairAt 2 1 f g 5)
    (.conj (ghNormReadHelper (ghNormRunLiteral_t 2 3 0 f g (plus6 ∘ u)) id f g)
      (ghNormOr (.conj (.equal 1 f) (ghNormLaneAt 0 f f g))
        (.conj (.neg (.equal 1 f)) (.neg (ghNormLaneAt 0 f f g)))))

/-- Two inputs object-code and map-code precede the parameters.
Queries in lane g stay in g. Queries in lane f undergo the actual
signed map on their decoded input. -/
noncomputable def ghNormSignedAsk_t {k} (p q : Fin k) (u : Fin 7 → Fin k) : Rt_form_m (k+2) :=
  .existsR (ghNormOr
    (.conj (ghNormPairAt 0 (plus3 q) (plus3 p) (plus3 q) 1)
      (ghNormLaneAt 0 (plus3 q) (plus3 p) (plus3 q)))
    (.conj (ghNormPairAt 0 (plus3 p) (plus3 p) (plus3 q) 1)
      (.existsR (.existsR (.existsR (ghNormSignedQueryBody_t p q u))))))

private theorem gh_norm_signed_good_exact {b : Basis M} {w R f g T A G H O c : M.Domain}
    (d : GhNormArithmeticDiagram Z b w R f g T A G)
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (hR : M.MemberSubset H R) (tag : GhNormTwoLanes w R f g H A O) (cr : M.mem c R)
    {k} (p q : Fin k) (u : Fin 7 → Fin k) (v : Fin k → M.Domain)
    (vf : v p = f) (vg : v q = g) (vr : ∀ i, M.mem (v i) R)
    (vals : ∀ i, Rd_entry_d (v (u i)) (ghNormArithmeticValues b R i) G) :
    Rt_truth_d O R (ghNormSignedGood_t p q u) (Fin.cases c v) ↔
      ∃ Y, GhNormSignedCodeCell (b:=b) R f g H c Y := by
  have body (a t : M.Domain) (ar : M.mem a R) (tr : M.mem t R) :
      let s : Fin (k+3) → M.Domain := Fin.cases t (Fin.cases a (Fin.cases c v))
      Rt_truth_d O R (ghNormSignedGoodBody_t p q u) s ↔
        GhCodePair w f g a t c ∧ GhGoodMapCode b R a := by
    let s : Fin (k+3) → M.Domain := Fin.cases t (Fin.cases a (Fin.cases c v))
    let f' := plus3 p
    let g' := plus3 q
    have sr : ∀ i, M.mem (s i) R := Fin.cases tr (Fin.cases ar (Fin.cases cr vr))
    have sf : s f'=f := vf
    have sg : s g'=g := vg
    have si : Kc_index_d J w (s f') (s g') := sf.symm ▸ sg.symm ▸ idx
    have pair := gh_norm_pair_at_truth (O:=O) Z real s 1 0 f' g' 2 si sr
    have eq' : s ∘ id = s := rfl
    have bd := (gh_norm_read_helper_exact Z real idx hR d.chart.sub tag
      (ghNormGoodLiteral_t 1 f' g' (plus3 ∘ u)) id f' g' s sf sg (fun i => sr i)).trans
      ((iff_of_eq (congrArg (Rt_truth_d A R (ghNormGoodLiteral_t 1 f' g' (plus3 ∘ u))) eq')).trans
        (gh_norm_good_literal_exact Z d real idx 1 f' g' (plus3 ∘ u) s sf sg sr vals))
    have sa : s 1 = a := rfl
    have st : s 0 = t := rfl
    have sc : s 2 = c := rfl
    exact and_congr (by simpa only [sf,sg,sa,st,sc] using pair) bd
  constructor
  · rintro ⟨a,ar,t,tr,h⟩
    obtain ⟨pair,good⟩ := (body a t ar tr).mp h
    exact gh_norm_signed_code_cell_exists Z cr ar tr (d.omega.symm ▸ pair) good
  · rintro ⟨_,_,a,t,ar,tr,pair,good,_⟩
    exact ⟨a,ar,t,tr,(body a t ar tr).mpr ⟨d.omega ▸ pair,good⟩⟩

private theorem gh_norm_signed_query_value {b : Basis M} {w R f g T A G H O c Y z l : M.Domain}
    (d : GhNormArithmeticDiagram Z b w R f g T A G)
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (hR : M.MemberSubset H R) (tag : GhNormTwoLanes w R f g H A O)
    (cell : GhNormSignedCodeCell (b:=b) R f g H c Y) (zr : M.mem z R) (lr : M.mem l R)
    {k} (p q : Fin k) (u : Fin 7 → Fin k) (v : Fin k → M.Domain)
    (vf : v p = f) (vg : v q = g) (vr : ∀ i, M.mem (v i) R)
    (vals : ∀ i, Rd_entry_d (v (u i)) (ghNormArithmeticValues b R i) G) :
    (∃ a, M.mem a R ∧ ∃ t, M.mem t R ∧ ∃ y, M.mem y R ∧
      Rt_truth_d O R (ghNormSignedQueryBody_t p q u)
        (Fin.cases y (Fin.cases t (Fin.cases a (Fin.cases z (Fin.cases l (Fin.cases c v))))))) ↔
      M.mem z Y := by
  obtain ⟨cr,a₀,t₀,ar₀,tr₀,code,good,read⟩ := cell
  have code' : GhCodePair w f g a₀ t₀ c := d.omega ▸ code
  have body (a t y : M.Domain) (ar : M.mem a R) (tr : M.mem t R) (yr : M.mem y R) :
      let s : Fin (k+6) → M.Domain := Fin.cases y
        (Fin.cases t (Fin.cases a (Fin.cases z (Fin.cases l (Fin.cases c v)))))
      Rt_truth_d O R (ghNormSignedQueryBody_t p q u) s ↔
        GhCodePair w f g a t c ∧ Read b a z y y ∧
          ((t=f ∧ M.mem y H) ∨ (t≠f ∧ ¬M.mem y H)) := by
    let s : Fin (k+6) → M.Domain := Fin.cases y
      (Fin.cases t (Fin.cases a (Fin.cases z (Fin.cases l (Fin.cases c v)))))
    let f' := plus6 p
    let g' := plus6 q
    have sr : ∀ i, M.mem (s i) R := Fin.cases yr
      (Fin.cases tr (Fin.cases ar (Fin.cases zr (Fin.cases lr (Fin.cases cr vr)))))
    have sf : s f'=f := vf
    have sg : s g'=g := vg
    have si : Kc_index_d J w (s f') (s g') := sf.symm ▸ sg.symm ▸ idx
    have pair := gh_norm_pair_at_truth (O:=O) Z real s 2 1 f' g' 5 si sr
    have eq' : s ∘ id = s := rfl
    have bd := (gh_norm_read_helper_exact Z real idx hR d.chart.sub tag
      (ghNormRunLiteral_t 2 3 0 f' g' (plus6 ∘ u)) id f' g' s sf sg (fun i => sr i)).trans
      ((iff_of_eq (congrArg (Rt_truth_d A R (ghNormRunLiteral_t 2 3 0 f' g' (plus6 ∘ u))) eq')).trans
        (gh_norm_run_literal_exact Z d real idx 2 3 0 f' g' (plus6 ∘ u) s sf sg sr vals))
    have ll := (gh_norm_lanes_read_at Z real idx hR d.chart.sub tag 0 f' g' s sf sg (sr 0)).1
    have ee : Rt_truth_d O R (.equal 1 f') s ↔ t=f := by
      change s 1 = s f' ↔ t=f
      rw [sf]
      rfl
    refine and_congr ?_ (and_congr bd ((gh_norm_or_eval _ _ s).trans ?_))
    · have sa : s 2 = a := rfl
      have st : s 1 = t := rfl
      have sc : s 5 = c := rfl
      simpa only [sf,sg,sa,st,sc] using pair
    · exact or_congr (and_congr ee ll.symm) (and_congr (not_congr ee) (not_congr ll.symm))
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  constructor
  · rintro ⟨a,ar,t,tr,y,yr,yes⟩
    obtain ⟨eq,run,sgn⟩ := (body a t y ar tr yr).mp yes
    obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf a ar) (rf t tr) (rf a₀ ar₀) (rf t₀ tr₀) eq code'
    exact (read z).mpr ⟨zr,y,yr,run,sgn⟩
  · intro zy
    obtain ⟨_,y,yr,run,sgn⟩ := (read z).mp zy
    exact ⟨a₀,ar₀,t₀,tr₀,y,yr,(body a₀ t₀ y ar₀ tr₀ yr).mpr ⟨code',run,sgn⟩⟩

theorem gh_norm_signed_ask_exact {b : Basis M} {w R f g T A G H O c Y l : M.Domain}
    (d : GhNormArithmeticDiagram Z b w R f g T A G)
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (hR : M.MemberSubset H R) (tag : GhNormTwoLanes w R f g H A O)
    (cell : GhNormSignedCodeCell (b:=b) R f g H c Y) (lr : M.mem l R)
    {k} (p q : Fin k) (u : Fin 7 → Fin k) (v : Fin k → M.Domain)
    (vf : v p = f) (vg : v q = g) (vr : ∀ i, M.mem (v i) R)
    (vals : ∀ i, Rd_entry_d (v (u i)) (ghNormArithmeticValues b R i) G) :
    M.mem l (ghNormPackedLanes Z w R f g A Y) ↔
      Rt_truth_d O R (ghNormSignedAsk_t p q u) (Fin.cases l (Fin.cases c v)) := by
  have body (z : M.Domain) (zr : M.mem z R) :
      let s : Fin (k+3) → M.Domain := Fin.cases z (Fin.cases l (Fin.cases c v))
      Rt_truth_d O R (ghNormOr
        (.conj (ghNormPairAt 0 (plus3 q) (plus3 p) (plus3 q) 1)
          (ghNormLaneAt 0 (plus3 q) (plus3 p) (plus3 q)))
        (.conj (ghNormPairAt 0 (plus3 p) (plus3 p) (plus3 q) 1)
          (.existsR (.existsR (.existsR (ghNormSignedQueryBody_t p q u)))))) s ↔
        (GhCodePair w f g z g l ∧ M.mem z A) ∨ (GhCodePair w f g z f l ∧ M.mem z Y) := by
    let s : Fin (k+3) → M.Domain := Fin.cases z (Fin.cases l (Fin.cases c v))
    let f' := plus3 p
    let g' := plus3 q
    have sr : ∀ i, M.mem (s i) R := Fin.cases zr (Fin.cases lr (Fin.cases cell.1 vr))
    have sf : s f'=f := vf
    have sg : s g'=g := vg
    have si : Kc_index_d J w (s f') (s g') := sf.symm ▸ sg.symm ▸ idx
    have pairG := gh_norm_pair_at_truth (O:=O) Z real s 0 g' f' g' 1 si sr
    have pairF := gh_norm_pair_at_truth (O:=O) Z real s 0 f' f' g' 1 si sr
    have gg := (gh_norm_lanes_read_at Z real idx hR d.chart.sub tag 0 f' g' s sf sg (sr 0)).2.symm
    have sz : s 0 = z := rfl
    have sl : s 1 = l := rfl
    exact (gh_norm_or_eval _ _ s).trans (or_congr
      (and_congr (by simpa only [sf,sg,sz,sl] using pairG) gg)
      (and_congr (by simpa only [sf,sg,sz,sl] using pairF)
        (gh_norm_signed_query_value Z d real idx hR tag cell zr lr p q u v vf vg vr vals)))
  have law := gh_norm_packed_lanes_law Z w R f g A Y l
  constructor
  · intro hl
    rcases ((law.mp hl).2) with ⟨z,zy,hl⟩ | ⟨z,za,hl⟩
    · have zr := gh_norm_signed_cell_subset cell z zy
      exact ⟨z,zr,(body z zr).mpr (.inr ⟨hl,zy⟩)⟩
    · have zr := d.chart.sub z za
      exact ⟨z,zr,(body z zr).mpr (.inl ⟨hl,za⟩)⟩
  · rintro ⟨z,zr,h⟩
    rcases (body z zr).mp h with ⟨p,za⟩ | ⟨p,zy⟩
    · exact law.mpr ⟨lr,.inr ⟨z,za,p⟩⟩
    · exact law.mpr ⟨lr,.inl ⟨z,zy,p⟩⟩

/-- The comparator contract is implemented by an actual arithmetic
diagram. It is not a hypothesis of this theorem. -/
theorem gh_norm_concrete_cone_template {b : Basis M} {w R f g T A G : M.Domain}
    (d : GhNormArithmeticDiagram Z b w R f g T A G)
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    {k} (p q : Fin k) (u : Fin 7 → Fin k) (v : Fin k → M.Domain)
    (vf : v p = f) (vg : v q = g) (vr : ∀ i, M.mem (v i) R)
    (vals : ∀ i, Rd_entry_d (v (u i)) (ghNormArithmeticValues b R i) G) :
    GhNormConeTemplate (b:=b) R f g (ghNormPackedLanes Z w R f g A) v
      (ghNormSignedGood_t p q u) (ghNormSignedAsk_t p q u) := by
  refine ⟨fun H _ l hl => ((gh_norm_packed_lanes_law Z w R f g A H l).mp hl).1,
    fun H Y hR yR => gh_norm_packed_lanes_inj Z real idx d.chart.sub hR yR,?_,?_⟩
  · intro H c hr cr
    exact gh_norm_signed_good_exact Z d real idx hr (gh_norm_packed_lanes_law Z w R f g A H)
      cr p q u v vf vg vr vals
  · intro H c Y hr cell l lr
    exact gh_norm_signed_ask_exact Z d real idx hr (gh_norm_packed_lanes_law Z w R f g A H)
      cell lr p q u v vf vg vr vals

#print axioms gh_norm_signed_ask_exact
#print axioms gh_norm_concrete_cone_template
end UltimateL.Intro.RankMarker