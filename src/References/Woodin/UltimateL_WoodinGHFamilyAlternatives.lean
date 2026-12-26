import UltimateL_WoodinGHBinarySolutions

/-! Diagnose failure of a single test. The alternatives use neither
the finite relational basis nor a forcing-cover hypothesis. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Maximality
open UltimateL.Intro.Remark44.Bounded
open UltimateL.Intro.WeakCollapse

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

/-- A nonempty projected real set with old parameters missing all old
reals. The set witness is allowed to be an arbitrary internal subset. -/
def GhMissedRealTest (r : H.Domain) (R : M.Domain) : Prop :=
  ∃ n, ∃ v : Fin n → H.Domain, (∀ i, H.mem (v i) r) ∧ ∃ p : Rt_form_m (n+1),
    (∃ D y, M.MemberSubset D R ∧ M.mem y R ∧
      Rt_truth_d D R p (Fin.cases y (Subtype.val ∘ v))) ∧
    ∀ D (y : H.Domain), M.MemberSubset D R → H.mem y r →
      ¬ Rt_truth_d D R p (Fin.cases y.val (Subtype.val ∘ v))

theorem gh_missed_real_iff {r : H.Domain} {R : M.Domain} :
    GhMissedRealTest Z r R ↔ ¬ GhRealHitAt Z r R := by
  constructor
  · rintro ⟨n,v,vr,p,ne,miss⟩ hit
    obtain ⟨D,y,sub,yr,h⟩ := hit v vr p ne
    exact miss D y sub yr h
  · intro bad
    apply Classical.byContradiction
    intro no
    apply bad
    intro n v vr p ne
    apply Classical.byContradiction
    exact fun empty => no ⟨n,v,vr,p,ne,fun D y ds yr h => empty ⟨D,y,ds,yr,h⟩⟩

variable (d : RankCut W)
local_alias "K" => d.model W
variable (k : K.Models ZFC)
local_alias "D" => ZFC.models_zf_l k

def GhFixedGoal (x f g E : M.Domain) (R : M.Domain) : Prop :=
  Rt_truth_d E R (ghTraceReal decode decode_closed) (fun j => [x,f,g].get j)

set_option maxHeartbeats 1800000 in
theorem gh_cut_family_alternatives {w r x f g : K.Domain} {R : M.Domain}
    (real : Baire_d (pairs k) w r) (upper : Baire_d J w.val.val R)
    (xr : K.mem x r) (idx : Kc_index_d (pairs k) w f g)
    (fail : ¬ GhFixedPass k w r x)
    (start : ∃ E, M.MemberSubset E R ∧ GhFixedGoal (M := M) x.val.val f.val.val g.val.val E R) :
    let goal := fun E => GhFixedGoal (M := M) x.val.val f.val.val g.val.val E R
    ((∀ a : GhQueryFamily Z r.val R goal, ¬ GhDecidesOld Z r.val R a.args a.pin) ∧
      GhBinarySolutions Z r.val R goal) ∨ GhMissedRealTest Z r.val R ∨
      ∃ (a : GhQueryFamily Z r.val R goal) (U : M.Domain) (T : K.Domain),
        GhDecidesOld Z r.val R a.args a.pin ∧ Od_d U ∧
        GhFamilyUnion (M := M) R (Subtype.val ∘ a.args) a.pin U ∧
        (∀ b, H.mem b T.val ↔ H.mem b r.val ∧ M.mem b.val U) ∧
        Rt_truth_d T r (ghTraceReal decode decode_closed) (fun j => [x,f,g].get j) ∧
        ¬ UniversalBaire (M := K) w r T := by
  intro goal
  let args : Fin 3 → H.Domain := fun j => [x.val,f.val,g.val].get j
  have ar : ∀ j, H.mem (args j) r.val :=
    Fin.cases xr (Fin.cases ((real.2 f).mpr (fn0_function_l (ZF.modelsKP D) idx.fst))
      (Fin.cases ((real.2 g).mpr (fn0_function_l (ZF.modelsKP D) idx.snd)) (fun j => j.elim0)))
  have same : Subtype.val ∘ args = fun j => [x.val.val,f.val.val,g.val.val].get j :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))
  let ψ := ghTraceReal decode decode_closed
  have read (E) : Rt_truth_d E R ψ (Subtype.val ∘ args) ↔ goal E :=
    Iff.of_eq (congrArg (Rt_truth_d E R ψ) same)
  obtain ⟨E,er,pass⟩ := start
  let root : GhQueryFamily Z r.val R goal :=
    ⟨3,args,ar,ψ,⟨E,er,(read E).mpr pass⟩,fun F _ => (read F).mp⟩
  by_cases choice : ∃ a : GhQueryFamily Z r.val R goal, GhDecidesOld Z r.val R a.args a.pin
  · obtain ⟨a,decides⟩ := choice
    by_cases hit : GhRealHitAt Z r.val R
    · obtain ⟨F,fr,pin⟩ := a.inhabited
      obtain ⟨U,T,od,law,tr,test,bad⟩ := gh_family_bad_trace Z d k real upper xr idx fail hit
        a.old decides fr pin (a.sound F fr pin)
      exact .inr (.inr ⟨a,U,T,decides,od,law,tr,test,bad⟩)
    · exact .inr (.inl ((gh_missed_real_iff Z).mpr hit))
  · have bad : ∀ a : GhQueryFamily Z r.val R goal, ¬ GhDecidesOld Z r.val R a.args a.pin :=
      fun a h => choice ⟨a,h⟩
    exact .inl ⟨bad,gh_binary_solutions Z root bad⟩

#print axioms gh_missed_real_iff
#print axioms gh_cut_family_alternatives
end UltimateL.Intro.RankMarker
