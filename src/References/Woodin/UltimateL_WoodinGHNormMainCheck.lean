import UltimateL_WoodinGHNormSignedMapCell
import UltimateL_WoodinGHSelectorRows

/-! Compile the minimum-main test by real quantifiers. The raw
legality test is run on each genuine signed pullback of the main
oracle, and the response reduction is also a real code. This is
separate from the lexicographic test and from choosing a candidate. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax
open UltimateL.Sealing UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- Interpret a real template in a two-part oracle: the main H may
change under a pullback but the arithmetic helper is kept fixed.
Both directions describe the actual continuous code cell. -/
structure GhNormConeTemplate {b : Basis M} (R f g : M.Domain)
    (pack : M.Domain → M.Domain) {k : Nat}
    (v : Fin k → M.Domain) (ok : Rt_form_m (k+1)) (ask : Rt_form_m (k+2)) : Prop where
  packSubset : ∀ H, M.MemberSubset H R → M.MemberSubset (pack H) R
  packInj : ∀ H Y, M.MemberSubset H R → M.MemberSubset Y R → pack H = pack Y → H=Y
  valid : ∀ H c, M.MemberSubset H R → M.mem c R →
    (Rt_truth_d (pack H) R ok (Fin.cases c v) ↔ ∃ Y, GhNormSignedCodeCell (b:=b) R f g H c Y)
  read : ∀ H c Y, M.MemberSubset H R → GhNormSignedCodeCell (b:=b) R f g H c Y → ∀ z, M.mem z R →
    (M.mem z (pack Y) ↔ Rt_truth_d (pack H) R ask (Fin.cases z (Fin.cases c v)))

private noncomputable def ghNormImp {k} (a b : Rt_form_m k) : Rt_form_m k :=
  .neg (.conj a (.neg b))
private noncomputable def ghNormIff {k} (a b : Rt_form_m k) : Rt_form_m k :=
  .conj (ghNormImp a b) (ghNormImp b a)

private theorem gh_norm_imp_eval {k} {A R : M.Domain} (a b : Rt_form_m k) (v : Fin k → M.Domain) :
    Rt_truth_d A R (ghNormImp a b) v ↔ (Rt_truth_d A R a v → Rt_truth_d A R b v) :=
  ⟨fun h x => Classical.byContradiction fun y => h ⟨x,y⟩,fun h p => p.2 (h p.1)⟩
private theorem gh_norm_iff_eval {k} {A R : M.Domain} (a b : Rt_form_m k) (v : Fin k → M.Domain) :
    Rt_truth_d A R (ghNormIff a b) v ↔ (Rt_truth_d A R a v ↔ Rt_truth_d A R b v) := by
  simp only [ghNormIff,Rt_truth_d,gh_norm_imp_eval]
  exact iff_iff_implies_and_implies.symm

private def normBackArgs {k : Nat} : Fin (k+1) → Fin (k+2) :=
  Fin.cases 0 (fun i => i.succ.succ)
private def normBackOracle {k : Nat} : Fin (k+1) → Fin (k+2) :=
  Fin.cases 1 (fun i => i.succ.succ)
private def normPointArgs {k : Nat} : Fin (k+2) → Fin (k+3) :=
  Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ))
private def normPointOracle {k : Nat} : Fin (k+1) → Fin (k+3) :=
  Fin.cases 2 (fun i => i.succ.succ.succ)

noncomputable def ghNormBackCheck {k : Nat} (ok : Rt_form_m (k+1))
    (ask : Rt_form_m (k+2)) : Rt_form_m (k+2) :=
  .conj (gh_rt_decode_m ask ok normBackArgs normBackOracle)
    (.forallR (ghNormIff (.holds 0) (gh_rt_decode_m ask ask normPointArgs normPointOracle)))

/-- Free slots are exactly the original k parameters. Neither the
competing payoff nor any intermediate selected real set is free. -/
noncomputable def ghNormMainCheck {k : Nat} (legal : Rt_form_m k)
    (ok : Rt_form_m (k+1)) (ask : Rt_form_m (k+2)) : Rt_form_m k :=
  .forallR (ghNormImp (.conj ok (gh_rt_decode_m ask legal Fin.succ id))
    (.existsR (ghNormBackCheck ok ask)))

theorem gh_norm_signed_cell_subset {b : Basis M} {R f g H c Y : M.Domain}
    (h : GhNormSignedCodeCell (b:=b) R f g H c Y) : M.MemberSubset Y R := by
  obtain ⟨_,_,_,_,_,_,_,read⟩ := h
  exact fun z hz => ((read z).mp hz).1

private theorem gh_norm_back_matrix {b : Basis M} {R f g H Y c d : M.Domain} {pack : M.Domain → M.Domain} {k : Nat}
    {v : Fin k → M.Domain} {ok : Rt_form_m (k+1)} {ask : Rt_form_m (k+2)}
    (parser : GhNormConeTemplate (b:=b) R f g pack v ok ask)
    (hr : M.MemberSubset H R) (h : GhNormSignedCodeCell (b:=b) R f g H c Y) (dr : M.mem d R)
    (vr : ∀ i, M.mem (v i) R) :
    Rt_truth_d (pack H) R (ghNormBackCheck ok ask) (Fin.cases d (Fin.cases c v)) ↔
      Rt_truth_d (pack Y) R ok (Fin.cases d v) ∧
      ∀ z, M.mem z R → (M.mem z (pack H) ↔ Rt_truth_d (pack Y) R ask (Fin.cases z (Fin.cases d v))) := by
  let s : Fin (k+2) → M.Domain := Fin.cases d (Fin.cases c v)
  have a₀ : s ∘ normBackArgs = Fin.cases d v :=
    funext (Fin.cases rfl (fun _ => rfl))
  have p₀ : s ∘ normBackOracle = Fin.cases c v :=
    funext (Fin.cases rfl (fun _ => rfl))
  have b₀ : ∀ i, M.mem (s (normBackArgs i)) R := by
    change ∀ i, M.mem ((s ∘ normBackArgs) i) R
    rw [a₀]
    exact Fin.cases dr vr
  have f₀ := gh_rt_decode_truth ask ok normBackArgs normBackOracle s
    (fun z zr => by simpa only [p₀] using parser.read H c Y hr h z zr) b₀
  rw [a₀] at f₀
  change (Rt_truth_d (pack H) R (gh_rt_decode_m ask ok normBackArgs normBackOracle) s ∧
    ∀ z, M.mem z R → Rt_truth_d (pack H) R
      (ghNormIff (.holds 0) (gh_rt_decode_m ask ask normPointArgs normPointOracle)) (Fin.cases z s)) ↔ _
  refine and_congr f₀ (forall_congr' fun z => forall_congr' fun (zr : M.mem z R) => ?_)
  let t : Fin (k+3) → M.Domain := Fin.cases z s
  have a₁ : t ∘ normPointArgs = Fin.cases z (Fin.cases d v) :=
    funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
  have p₁ : t ∘ normPointOracle = Fin.cases c v :=
    funext (Fin.cases rfl (fun _ => rfl))
  have b₁ : ∀ i, M.mem (t (normPointArgs i)) R := by
    change ∀ i, M.mem ((t ∘ normPointArgs) i) R
    rw [a₁]
    exact Fin.cases zr (Fin.cases dr vr)
  have f₁ := gh_rt_decode_truth ask ask normPointArgs normPointOracle t
    (fun u ur => by simpa only [p₁] using parser.read H c Y hr h u ur) b₁
  rw [a₁] at f₁
  exact (gh_norm_iff_eval (.holds 0) _ t).trans (iff_congr Iff.rfl f₁)

theorem gh_norm_back_real_iff {b : Basis M} {R f g H Y c : M.Domain} {pack : M.Domain → M.Domain} {k : Nat}
    {v : Fin k → M.Domain} {ok : Rt_form_m (k+1)} {ask : Rt_form_m (k+2)}
    (basis : b.Valid Z R) (idx : Kc_index_d J b.w f g) (parser : GhNormConeTemplate (b:=b) R f g pack v ok ask)
    (hR : M.MemberSubset H R) (h : GhNormSignedCodeCell (b:=b) R f g H c Y)
    (vr : ∀ i, M.mem (v i) R) :
    (∃ d, M.mem d R ∧ Rt_truth_d (pack H) R (ghNormBackCheck ok ask) (Fin.cases d (Fin.cases c v))) ↔
      GhSignedReducible Z R b.T H Y := by
  have yr := gh_norm_signed_cell_subset h
  constructor
  · rintro ⟨d,dr,back⟩
    obtain ⟨good,eq⟩ := (gh_norm_back_matrix parser hR h dr vr).mp back
    obtain ⟨X,dy⟩ := (parser.valid Y d yr dr).mp good
    have xr := gh_norm_signed_cell_subset dy
    have hsub := parser.packSubset H hR
    have xsub := parser.packSubset X xr
    have e : pack H = pack X := Z.1.eq_of_same_members (pack H) (pack X) fun z => by
      constructor
      · intro hz
        have zz := hsub z hz
        exact (parser.read Y d X yr dy z zz).mpr ((eq z zz).mp hz)
      · intro zx
        have zz := xsub z zx
        exact (eq z zz).mpr ((parser.read Y d X yr dy z zz).mp zx)
    exact (parser.packInj H X hR xr e).symm ▸ gh_norm_signed_code_cell_sound Z dy
  · intro reverse
    obtain ⟨d,sound⟩ := gh_norm_signed_code_cell_complete Z basis idx reverse
    have dr := sound.1
    exact ⟨d,dr,(gh_norm_back_matrix parser hR h dr vr).mpr ⟨
      (parser.valid Y d yr dr).mpr ⟨H,sound⟩,parser.read Y d H yr sound⟩⟩

/-- Exact equivalence: the actual real template yields the main
minimality condition. Every reverse reduction is admitted through a
concrete real code, not a simultaneous choice of reduction witnesses. -/
theorem gh_norm_main_check_exact {b : Basis M} {R f g H : M.Domain}
    {pack : M.Domain → M.Domain} {k : Nat}
    {v : Fin k → M.Domain} {ok : Rt_form_m (k+1)} {ask : Rt_form_m (k+2)}
    (basis : b.Valid Z R) (idx : Kc_index_d J b.w f g)
    (parser : GhNormConeTemplate (b:=b) R f g pack v ok ask)
    (hr : M.MemberSubset H R) (vr : ∀ i, M.mem (v i) R) (legal : Rt_form_m k) :
    Rt_truth_d (pack H) R (ghNormMainCheck legal ok ask) v ↔
      ∀ Y, Rt_truth_d (pack Y) R legal v → GhSignedReducible Z R b.T Y H →
        GhSignedReducible Z R b.T H Y := by
  have legality {c Y} (h : GhNormSignedCodeCell (b:=b) R f g H c Y) :
      Rt_truth_d (pack H) R (gh_rt_decode_m ask legal Fin.succ id) (Fin.cases c v) ↔
        Rt_truth_d (pack Y) R legal v := by
    let s : Fin (k+1) → M.Domain := Fin.cases c v
    have a : s ∘ Fin.succ = v := funext fun _ => rfl
    have p : s ∘ id = Fin.cases c v := rfl
    have eq := gh_rt_decode_truth ask legal Fin.succ id s
      (fun z zr => by simpa only [p] using parser.read H c Y hr h z zr) (fun i : Fin k => vr i)
    rwa [a] at eq
  have parse (c : M.Domain) :
      Rt_truth_d (pack H) R
        (ghNormImp (.conj ok (gh_rt_decode_m ask legal Fin.succ id)) (.existsR (ghNormBackCheck ok ask)))
        (Fin.cases c v) ↔
      ((Rt_truth_d (pack H) R ok (Fin.cases c v) ∧
        Rt_truth_d (pack H) R (gh_rt_decode_m ask legal Fin.succ id) (Fin.cases c v)) →
        ∃ d, M.mem d R ∧ Rt_truth_d (pack H) R (ghNormBackCheck ok ask) (Fin.cases d (Fin.cases c v))) :=
    gh_norm_imp_eval _ _ _
  constructor
  · intro check Y good red
    obtain ⟨c,h⟩ := gh_norm_signed_code_cell_complete Z basis idx red
    have rev' := (parse c).mp (check c h.1)
      ⟨(parser.valid H c hr h.1).mpr ⟨Y,h⟩,(legality h).mpr good⟩
    exact (gh_norm_back_real_iff Z basis idx parser hr h vr).mp rev'
  · intro least
    intro c cr
    exact (parse c).mpr fun ⟨code,hit⟩ => by
      obtain ⟨Y,h⟩ := (parser.valid H c hr cr).mp code
      exact (gh_norm_back_real_iff Z basis idx parser hr h vr).mpr
        (least Y ((legality h).mp hit) (gh_norm_signed_code_cell_sound Z h))

#print axioms gh_norm_back_real_iff
#print axioms gh_norm_main_check_exact
end UltimateL.Intro.RankMarker