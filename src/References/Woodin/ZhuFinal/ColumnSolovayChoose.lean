import ColumnSolovayMinimum

/-! Select the least actual ordinal witnessing a unique successful
predicate inside a weak transitive layer. Only the surrounding ZF
model performs separation, so no local Separation or well-foundedness
outside the model is assumed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
namespace EmptyBasis
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z

private def qSlots : Fin 7 → Term 8 :=
  Fin.cases .newest (fun i => .bound i.succ.succ)

private noncomputable def qSchema (ψ : Rt_form_m 3) : UnarySchema 7 :=
  ⟨closedₛ[lr_rel_closed_l _ (atQ_closed ψ) _ _ rfl
    (Fin.cases rfl (fun _=>rfl))] lr_rel_m (atQ ψ) (.bound 1) qSlots⟩

set_option maxHeartbeats 1200000 in
include Z in
theorem least_local_q {T : M.Domain} (tr : M.TransitiveSet T)
    (ne : Nonempty {z // M.mem z T}) (ψ : Rt_form_m 3) (ρ : Env (rt_model_l T ne) 6)
    (goodHere : Formula.satisfies ρ (good ψ)) :
    ∃ q E, UniqueRow ψ ρ q E ∧
      (∀ a, (rt_model_l T ne).mem a q → ¬ ∃ F, UniqueRow ψ ρ a F) ∧
      ∀ a F, UniqueRow ψ ρ a F →
        (∀ b, (rt_model_l T ne).mem b a → ¬ ∃ G, UniqueRow ψ ρ b G) → F = E := by
  let N := rt_model_l T ne
  let η : Env M 6 := image_env_l (fun x : N.Domain => x.val) ρ
  let envQ := η.push T
  have qr (q : N.Domain) : (qSchema ψ).denote envQ q.val ↔ ∃ E, UniqueRow ψ ρ q E := by
    let formula := lr_rel_m (atQ ψ) (.bound 1 : Term 8) qSlots
    have b :
        (qSchema ψ).denote envQ q.val ↔ Formula.satisfies (envQ.push q.val) formula :=
      UnarySchema.read_open formula (lr_rel_closed_l _ (atQ_closed ψ) _ _ rfl
        (Fin.cases rfl (fun _=>rfl))) envQ q.val
    exact b.trans ((sc_relative_sat_l tr ne _ (atQ_closed ψ) (ρ.push q) (envQ.push q.val)
      (.bound 1) qSlots rfl (Fin.cases rfl (fun _=>rfl))).trans (atQ_read ψ ρ q))
  obtain ⟨D,ds⟩ := ZF.separates_l Z (qSchema ψ) envQ T
  have memD (q : N.Domain) : M.mem q.val D ↔ ∃ E, UniqueRow ψ ρ q E :=
    (ds q.val).trans ((and_iff_right q.property).trans (qr q))
  obtain ⟨_,a,B,ab⟩ := (good_read ψ ρ).mp goodHere
  obtain ⟨q,qd,min⟩ := KP.mem_minimal_exists_d K ⟨a.val,(memD a).mpr ⟨B,ab⟩⟩
  let q' : N.Domain := ⟨q,((ds q).mp qd).1⟩
  obtain ⟨E,qe⟩ := (memD q').mp qd
  have least a (aq : N.mem a q') : ¬ ∃ F, UniqueRow ψ ρ a F :=
    fun h => min a.val ((memD a).mpr h) aq
  have ord (a F : N.Domain) (af : UniqueRow ψ ρ a F) : M.IsOrdinal a.val := by
    exact (KP.ord0_sat_l K _ (.bound 1)).mp
      ((rt_model_delta_l tr ne (KP.ord0_delta_l (.bound 1)) ((ρ.push a).push F)).mp (row_ord ψ ρ a F af.1))
  refine ⟨q',E,qe,least,?_⟩
  intro a F af min'
  rcases KP.ordinal_trichotomy_l K (ord a F af) (ord q' E qe) with eq|lt|gt
  · obtain rfl : a=q' := Subtype.ext eq
    exact (rt_model_ext_l Z.1 tr ne).eq_of_same_members F E (qe.2 F af.1)
  · exact (least a lt ⟨F,af⟩).elim
  · exact (min' q' gt ⟨E,qe⟩).elim

include Z in
theorem selected_sign {T : M.Domain} (tr : M.TransitiveSet T)
    (ne : Nonempty {z // M.mem z T}) (ψ : Rt_form_m 3) (ρ : Env (rt_model_l T ne) 6)
    (goodHere : Formula.satisfies ρ (good ψ)) :
    ∃ q E : (rt_model_l T ne).Domain, UniqueRow ψ ρ q E ∧
      ∀ z : (rt_model_l T ne).Domain, ∀ sign : Bool,
        Formula.satisfies (append ρ z) (signed ψ sign) ↔
        (if sign then M.mem z.val E.val else ¬ M.mem z.val E.val) := by
  obtain ⟨q,E,qe,min,unique⟩ := least_local_q Z tr ne ψ ρ goodHere
  refine ⟨q,E,qe,fun z sign => (signed_read ψ ρ z sign).trans ?_⟩
  constructor
  · rintro ⟨a,F,af,am,h⟩
    obtain rfl := unique a F af am
    exact h
  · exact fun h => ⟨q,E,qe,min,h⟩

include Z in
/-- The original fixed predicate is checked by the actually bounded
subformula of the local selector. No absolute interpretation of the
non-bounded ordinal-definition matrix is required. -/
theorem chosen_global_read {T : M.Domain} (tr : M.TransitiveSet T)
    (ne : Nonempty {z // M.mem z T}) (ψ : Rt_form_m 3) (ρ : Env (rt_model_l T ne) 6)
    (q E : (rt_model_l T ne).Domain) (row' : UniqueRow ψ ρ q E) :
    M.MemberSubset E.val (ρ.bound 1).val ∧
      Rt_truth_d E.val (ρ.bound 1).val ψ (fun i => (ρ.bound ⟨i.val+2,by omega⟩).val) := by
  let N := rt_model_l T ne
  let η : Env N 8 := (ρ.push q).push E
  have row0 : Formula.satisfies η (row ψ) := row'.1
  obtain ⟨_,sub,_,test⟩ : Formula.satisfies η (KP.ord0_m (.bound 1)) ∧
      Formula.satisfies η (Formula.subset .newest (.bound 3)) ∧
      Formula.satisfies η (ghValue_m (.bound 1) (.bound 2) (.bound 7) .newest) ∧
      Formula.satisfies η (rt_lower_m ψ .newest (.bound 3) (fun i=>.bound ⟨i.val+4,by omega⟩)) := by
    exact (Formula.satisfies_conj_iff ..).mp row0 |>.imp_right
      (fun h => (Formula.satisfies_conj_iff ..).mp h |>.imp_right (Formula.satisfies_conj_iff ..).mp)
  have sub' := (rt_model_delta_l tr ne (.atom ..) η).mp sub
  have pass := (rt_model_delta_l tr ne (rt_lower_delta_l ..) η).mp test
  have hs := (Formula.satisfies_subset_iff ..).mp sub'
  have hh := (rt_lower_sat_l Z.1 ..).mp pass
  exact ⟨hs,by
    have eq : (fun i : Fin 3 => (Definitional.Term.bound ⟨i.val+4,by omega⟩).eval
        (image_env_l Subtype.val η)) = fun i => (ρ.bound ⟨i.val+2,by omega⟩).val :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))
    exact eq ▸ hh⟩

#print axioms least_local_q
#print axioms selected_sign
#print axioms chosen_global_read
end EmptyBasis
end UltimateL.Intro.RankMarker
