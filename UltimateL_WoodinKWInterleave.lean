import UltimateL_WoodinKWPrefixForcing

/-! For an externally countable model, interleave additional external
requirements with all of its actual dense sets. Each requirement need
only have a stronger solution from each condition. Neither definability
of that collection of solutions nor closure of the forcing is needed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 460000
open LargeCardinal Pmax


include Z
theorem gh_kw_from_global {B O : M.Domain} {U : M.Domain → Prop} (ord : Cond_order_d M B O B)
    (proper : ∀ p,U p → M.mem p B) (inh : ∃p,U p)
    (up : ∀ p q,U p → M.mem q B → Entry_d M p q O → U q)
    (dir : ∀ p q,U p → U q → ∃r,U r ∧ Entry_d M r p O ∧ Entry_d M r q O)
    (meets : ∀ D,Dense_set_d M B O B D → ∃ q,U q ∧ M.mem q D) :
    Generic_d M B O B U := by
  have pro p hp : M.mem p B ∧ p ≠ B := ⟨proper p hp,fun eq => KP.mem_irrefl_d K B (eq ▸ proper p hp)⟩
  refine ⟨pro,inh,up,dir,?_⟩
  intro p hp D d
  obtain ⟨E,dense,read⟩ := dense_globalize_l Z ord (proper p hp) d
  obtain ⟨q,hq,qe⟩ := meets E dense
  rcases ((read q).mp qe).2.2 with no|yes
  · obtain ⟨r,hr,rq,rp⟩ := dir q p hq hp
    exact (no ⟨r,⟨(pro r hr).1,(pro r hr).2,rq⟩,rp⟩).elim
  · exact ⟨q,hq,yes.2⟩

theorem gh_kw_interleave {B O : M.Domain} (ord : Cond_order_d M B O B)
    (count : ∃ f : Nat → M.Domain,Function.Surjective f) (ne : ∃ b,M.mem b B)
    (job : Nat → M.Domain → Prop)
    (extend : ∀ n p,M.mem p B → ∃ q,M.mem q B ∧ Entry_d M q p O ∧ job n q) :
    ∃ U,Generic_d M B O B U ∧ ∀ n,∃ p,U p ∧ job n p := by
  obtain ⟨d,onto⟩ := count
  obtain ⟨b,hb⟩ := ne
  let P := {p // M.mem p B}
  have step (n : Nat) (p : P) : ∃ q : P, Entry_d M q.val p.val O ∧ job n q.val ∧
      (Dense_set_d M B O B (d n) → ∃ r,M.mem r B ∧ M.mem r (d n) ∧ Entry_d M q.val r O) := by
    by_cases h : Dense_set_d M B O B (d n)
    · obtain ⟨r,rp,rd⟩ := h.2 p.val p.property (fun eq => KP.mem_irrefl_d K B (Eq.mp (congrArg (fun a => M.mem a B) eq) p.property))
      obtain ⟨q,qb,qr,done'⟩ := extend n r rp.1
      exact ⟨⟨q,qb⟩,ord.trans q r p.val qb rp.1 p.property qr rp.2.2,done',fun _ => ⟨r,rp.1,rd,qr⟩⟩
    · obtain ⟨q,qb,qp,done'⟩ := extend n p.val p.property
      exact ⟨⟨q,qb⟩,qp,done',fun hd => (h hd).elim⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice (fun n => Classical.axiomOfChoice (step n))
  let s : Nat → P := Nat.rec ⟨b,hb⟩ (fun n p => f n p)
  have descend {n m} (h : n ≤ m) : Entry_d M (s m).val (s n).val O := by
    induction h with
    | refl => exact ord.refl _ (s n).property
    | @step m _ ih =>
      exact ord.trans (s (m+1)).val (s m).val (s n).val (s (m+1)).property (s m).property
        (s n).property (hf m (s m)).1 ih
  let U p := M.mem p B ∧ ∃ n,Entry_d M (s n).val p O
  have hit n : U (s n).val := ⟨(s n).property,n,ord.refl _ (s n).property⟩
  refine ⟨U,gh_kw_from_global Z ord (fun p h => h.1) ⟨_,hit 0⟩ ?_ ?_ ?_,
    fun n => ⟨_,hit (n+1),(hf n (s n)).2.1⟩⟩
  · rintro p q ⟨hp,n,sp⟩ hq pq
    exact ⟨hq,n,ord.trans _ _ _ (s n).property hp hq sp pq⟩
  · rintro p q ⟨hp,n,sp⟩ ⟨hq,m,sq⟩
    exact ⟨_,hit (max n m),ord.trans _ _ _ (s (max n m)).property (s n).property hp
      (descend (Nat.le_max_left n m)) sp,ord.trans _ _ _ (s (max n m)).property (s m).property hq
      (descend (Nat.le_max_right n m)) sq⟩
  · intro D hd
    obtain ⟨n,rfl⟩ := onto D
    obtain ⟨r,rb,rd,sr⟩ := (hf n (s n)).2.2 hd
    exact ⟨r,⟨rb,n+1,sr⟩,rd⟩

#print axioms gh_kw_interleave
end UltimateL.Intro.RankMarker
