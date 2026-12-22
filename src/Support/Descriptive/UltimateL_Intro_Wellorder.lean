import UltimateL_Intro_Separation
import YesMetaZFC.Model.SetTheory.Images.RelationCodeImage

/-!
# A second obstruction: wellordering just the reals

Neither full choice nor an ultrafilter is necessary. A wellorder of R
selects one representative in each orbit under finite changes and tail
complementation of a digit. The class testing eventual agreement with
the representative has the forbidden bounded colour property.
-/

namespace UltimateL.Intro.Category
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive
universe u
variable {M : Structure.{u}} {w R d O r s t : M.Domain}

set_predicate Same / same_m (w d r s) in M :=
  ⟪∃ n ∈ w, ∀ i ∈ w, i ∉ n → (rd_entry0_sat_l(i,d,r) ↔ rd_entry0_sat_l(i,d,s))⟫

set_predicate Opp / opp_m (w d r s) in M :=
  ⟪∃ n ∈ w, ∀ i ∈ w, i ∉ n → (rd_entry0_sat_l(i,d,s) ↔ ¬rd_entry0_sat_l(i,d,r))⟫

set_predicate Orbit / orbit_m (w d r t) in M :=
  ⟪Same(w,d,r,t) ∨ Opp(w,d,r,t)⟫

set_predicate MinRep / minRep_m (w R d O r t) in M :=
  ⟪Orbit(w,d,r,t) ∧ ∀ u ∈ R, Orbit(w,d,r,u) →
     Formula.satisfies_extensionalEq_iff_eq(t,u) ∨ rd_entry0_sat_l(t,u,O)⟫

theorem Opp.symm (h : Opp (M := M) w d r s) : Opp (M := M) w d s r := by
  obtain ⟨n, hn, back⟩ := h
  refine ⟨n, hn, ?_⟩
  intro i hi ni
  rw [back i hi ni, Classical.not_not]

variable (Z : M.Models ZF) (hw : M.IsOmega w)
include Z hw

private theorem larger {n m} (hn : M.mem n w) (hm : M.mem m w) :
    ∃ k, M.mem k w ∧ M.MemberSubset n k ∧ M.MemberSubset m k := by
  have wo := hw.isOrdinal (ZF.modelsKP Z)
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (wo.mem hn) (wo.mem hm) with rfl | lt | gt
  · exact ⟨_, hn, fun _ => id, fun _ => id⟩
  · exact ⟨_, hm, (wo.mem hm).transitive _ lt, fun _ => id⟩
  · exact ⟨_, hn, fun _ => id, (wo.mem hn).transitive _ gt⟩

theorem Opp.same (h : Opp (M := M) w d r s) :
    Same (M := M) w d r t ↔ Opp (M := M) w d s t := by
  obtain ⟨n, hn, a⟩ := h
  constructor
  · rintro ⟨m, hm, b⟩
    obtain ⟨k, hk, nk, mk⟩ := larger Z hw hn hm
    refine ⟨k, hk, fun i hi ni => ?_⟩
    rw [a i hi (fun e => ni (nk i e)), b i hi (fun e => ni (mk i e)), Classical.not_not]
  · rintro ⟨m, hm, b⟩
    obtain ⟨k, hk, nk, mk⟩ := larger Z hw hn hm
    refine ⟨k, hk, fun i hi ni => ?_⟩
    rw [b i hi (fun e => ni (mk i e)), a i hi (fun e => ni (nk i e)), Classical.not_not]

theorem Opp.not_same (h : Opp (M := M) w d r s) : ¬ Same (M := M) w d r s := by
  obtain ⟨n, hn, a⟩ := h
  rintro ⟨m, hm, b⟩
  obtain ⟨k, hk, nk, mk⟩ := larger Z hw hn hm
  have no := KP.mem_irrefl_d (ZF.modelsKP Z) k
  exact iff_not_self ((b k hk (fun e => no (mk _ e))).trans (a k hk (fun e => no (nk _ e))))

theorem Opp.orbit (h : Opp (M := M) w d r s) :
    Orbit (M := M) w d r t ↔ Orbit (M := M) w d s t :=
  (or_congr (Opp.same Z hw h) (Opp.same Z hw h.symm).symm).trans or_comm

theorem Opp.minRep (h : Opp (M := M) w d r s) :
    MinRep (M := M) w R d O r t ↔ MinRep (M := M) w R d O s t := by
  exact and_congr (Opp.orbit Z hw h) ⟨fun a u hu b => a u hu ((Opp.orbit Z hw h).mpr b),
    fun a u hu b => a u hu ((Opp.orbit Z hw h).mp b)⟩

variable (wo : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) O R)
include wo

theorem rep_exists (hr : M.mem r R) (d : M.Domain) :
    ∃ t, M.mem t R ∧ MinRep (M := M) w R d O r t := by
  obtainₛ S, hs := ⟪s ∈ R | Orbit(w,d,r,s)⟫
  obtain ⟨e, _, he⟩ := hw.1.1
  have mem := (hs r).mpr ⟨hr, Or.inl ⟨e, he, fun _ _ _ => Iff.rfl⟩⟩
  obtain ⟨t, ht, least⟩ := wo.least S (fun x hx => ((hs x).mp hx).1) ⟨r, mem⟩
  obtain ⟨tr, orb⟩ := (hs t).mp ht
  exact ⟨t, tr, orb, fun u hu us =>
    (least u ((hs u).mpr ⟨hu, us⟩)).imp (Z.1.eq_of_same_members t u) id⟩

omit hw in
theorem MinRep.unique {w u} (ht : M.mem t R) (hu : M.mem u R)
    (a : MinRep (M := M) w R d O r t) (b : MinRep (M := M) w R d O r u) : t = u := by
  rcases a.2 u hu b.1 with e | f
  · exact e
  rcases b.2 t ht a.1 with e | g
  · exact e.symm
  exact (wo.linear.2.1.1 t ht (wo.linear.2.1.2 t ht u hu t ht f g)).elim

/-- In ZF a wellorder of R is already enough to produce the bad colour.
We need no wellorder of the sets of reals. -/
theorem color_of_wellorder (d : M.Domain) :
    ∃ A, M.MemberSubset A R ∧ TailColor (M := M) w R d A := by
  obtainₛ A, law := ⟪r ∈ R | ∃ t ∈ R, MinRep(w,R,d,O,r,t) ∧ Same(w,d,r,t)⟫
  have read {r t} (hr : M.mem r R) (ht : M.mem t R)
      (a : MinRep (M := M) w R d O r t) : M.mem r A ↔ Same (M := M) w d r t := by
    refine (law r).trans ⟨?_, fun h => ⟨hr, t, ht, a, h⟩⟩
    rintro ⟨_, u, hu, b, same⟩
    exact MinRep.unique Z wo hu ht b a ▸ same
  refine ⟨A, fun r hr => ((law r).mp hr).1, ?_⟩
  intro r hr s hs n hn flip
  have opp : Opp (M := M) w d r s := ⟨n, hn, flip⟩
  obtain ⟨t, ht, a⟩ := rep_exists Z hw wo hr d
  have b := (Opp.minRep Z hw opp).mp a
  rw [read hr ht a, read hs ht b, Opp.same Z hw opp]
  exact ⟨fun h => Opp.not_same Z hw h, fun no => Or.resolve_left b.1 no⟩

end UltimateL.Intro.Category

namespace UltimateL.Intro
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing Category
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

/-- The two coordinates of every pair already lie in the inner model
by fullness on members twice. -/
theorem reflect_relation (Z : M.Models ZF) (ZN : N.Models ZF)
    {e : N.Domain → M.Domain} (inner : Im_d e) {O : N.Domain}
    (rel : M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) (e O)) :
    N.IsSetRelation (kp_pair_l (ZF.modelsKP ZN)) O := by
  intro p hp
  obtain ⟨a,b,pair⟩ := rel (e p) ((inner.full O _).mpr ⟨p, hp, rfl⟩)
  have kp : KPair_d M (e p) a b := pair
  obtain ⟨s,t,_,ht,pt⟩ := pair
  obtain ⟨u, _, rfl⟩ := (inner.full p t).mp ((pt t).mpr (Or.inr rfl))
  obtain ⟨x, _, rfl⟩ := (inner.full u a).mp ((ht a).mpr (Or.inl rfl))
  obtain ⟨y, _, rfl⟩ := (inner.full u b).mp ((ht b).mpr (Or.inr rfl))
  let ρ : Env N 3 := ⟨fun i => [p,x,y].get i,fun _ => p⟩
  have sat := (kpair0_sat_l Z.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)).mpr kp
  have tr := delta0_image_l e inner.inj inner.full
    (kpair0_delta_l (.bound 0) (.bound 1) (.bound 2)) ρ
  exact ⟨x, y, (kpair0_sat_l ZN.1 ρ (.bound 0) (.bound 1) (.bound 2)).mp (tr.mpr sat)⟩

theorem inner_wellorder (Z : M.Models ZF) (ZN : N.Models ZF)
    {e : N.Domain → M.Domain} (inner : Im_d e) {O R : N.Domain}
    (wo : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) (e O) (e R)) :
    N.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP ZN)) O R :=
  wellorder_reflect_l _ _ e inner.inj inner.full (reflect_relation Z ZN inner wo.linear.1) wo

/-- No wellorder of the ambient real space can be in the relative
constructible model. This rules out a wellorder there in the model's
own sense, not merely a wellorder recognised by the ambient model. -/
theorem trace_not_wellorder (CM : M.Models ZFC) {w R Γ S : M.Domain}
    (reals : Baire_d (pairs CM) w R) (good : TopGamma (M := M) w R Γ)
    (trace : Trace (M := M) R Γ) (seed : Seed (M := M) R Γ S)
    {r O : (relativeModel (ZFC.models_zf_l CM) S).Domain}
    (eq : r.val = R) : ¬ (relativeModel (ZFC.models_zf_l CM) S).IsSetCodedWellOrder
      (kp_pair_l (ZF.modelsKP (la_model_zf_l S (ZFC.models_zf_l CM) seed.transitive))) O r := by
  intro wo
  subst R
  let Z := ZFC.models_zf_l CM
  let W := la_model_zf_l S Z seed.transitive
  have inner := la_inner_l Z seed.transitive
  obtain ⟨v, hv⟩ := ZF.exists_omega W
  have om := image_omega_kp_l Subtype.val inner.inj inner.full W (ZF.modelsKP Z) hv
  obtain rfl := reals.1.eq_l Z.1 om
  obtain ⟨d, _, hd⟩ := hv.1.1
  obtain ⟨A, sub, col⟩ := color_of_wellorder W hv wo d
  have bad := (color_image inner W Z col).not_ub CM reals (d := d.val) hd
  obtain ⟨p,T,hp,ht,all⟩ := trace
  obtain rfl := seed.unique Z (S' := T) ⟨p,hp,ht⟩
  have ext : M.MemberSubset A.val r.val := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (inner.full A x).mp hx
    exact sub y hy
  exact bad ((good _).mp ((all _).mpr ⟨ext, A.property⟩)).2

/-- Even a wellorder in the ambient sense whose graph is merely a
member of L(ℝ, Γ) is impossible. -/
theorem trace_no_order_graph (CM : M.Models ZFC) {w R Γ S O : M.Domain}
    (reals : Baire_d (pairs CM) w R) (good : TopGamma (M := M) w R Γ)
    (trace : Trace (M := M) R Γ) (seed : Seed (M := M) R Γ S)
    (wo : M.IsSetCodedWellOrder (pairs CM) O R) : ¬ La_d S O := by
  intro graph
  let Z := ZFC.models_zf_l CM
  let K := ZF.models_kpi_l Z
  let N := relativeModel Z S
  let W := la_model_zf_l S Z seed.transitive
  have inner := la_inner_l Z seed.transitive
  obtain ⟨p, hp, ht⟩ := seed
  let r : N.Domain := ⟨R, la_transitive_l S K ht.1 (la_seed_l S K)
    (ht.1 _ ht.2.1 _ ((hp R).mpr (Or.inl rfl)))⟩
  let o : N.Domain := ⟨O, graph⟩
  have ref := inner_wellorder Z W inner (R := r) (O := o) wo
  exact trace_not_wellorder CM reals good trace ⟨p,hp,ht⟩ (r := r) rfl ref

/-- An alternative, weaker choice requirement than all of AC: only
the real space needs a wellorder in the relative Jensen model. -/
def WoodinWellorder : Prop :=
  ∀ (A : Structure.{0}) (C : A.Models ZFC), (∃ e : Nat → A.Domain, Function.Surjective e) →
    Ultimate (ZFC.models_zf_l C) → ∀ {w R Γ : A.Domain}, Baire_d (pairs C) w R →
      TopGamma (M := A) w R Γ → ∃ S, ∃ seed : Seed (M := A) R Γ S,
        ∃ r O : (relativeModel (ZFC.models_zf_l C) S).Domain, r.val = R ∧
          (relativeModel (ZFC.models_zf_l C) S).IsSetCodedWellOrder
            (kp_pair_l (ZF.modelsKP (la_model_zf_l S (ZFC.models_zf_l C) seed.transitive))) O r

theorem WoodinWellorder.separation (wo : WoodinWellorder) : CountableSeparation := by
  intro A C cnt u w R Γ reals good trace
  obtain ⟨S, seed, r, O, eq, ord⟩ := wo A C cnt u reals good
  exact trace_not_wellorder C reals good trace seed eq ord

theorem cor38_of_wellorder (hyp : NativeInputs.{0}) (wo : WoodinWellorder) :
    Derives ultimateZFC (negative supercompactSentence) :=
  native_cor38 hyp wo.separation

theorem cor39_of_wellorder (hyp : NativeInputs.{0}) (wo : WoodinWellorder)
    (con : Consistent conjectureTheory) :
    ¬ ∃ χ : UnarySchema 1, ProvesCandidate conjectureTheory χ :=
  native_no_definable_candidate hyp wo.separation con

end UltimateL.Intro
