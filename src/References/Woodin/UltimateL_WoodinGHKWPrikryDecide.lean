import UltimateL_WoodinGHKWPrikryPath
import YesMetaZFC.Model.Forcing.Truth.ClosedTruth

/-! Koellner–Woodin 6.18: actual direct decision, with a uniquely
defined upper part, not just compatible decision after extending the
stem. The argument uses the maximal avoiding kernel and works without
an enumeration of the ground or external standardness of finite words. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Descriptive Internal FilterZF
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2500000

structure GhKWFrame (w D U S E P O : M.Domain) : Prop where
  omega : M.IsOmega w
  filter : Maximal_d (ℳ:=M) D U
  word : Fseq_space_d J w D S
  upper : M.IsFunctionSpace J E S U
  cond : M.IsCartesianProduct J P S E
  order : GhKWOrder Z S P O
  preorder : Cond_order_d M P O P

set_predicate GhKWPositive / ghKWPositive_m (S E C A) in M using Z.1 :=
  ⟪∀ s, s∈A ↔ s∈S ∧ ∃ F∈E, ∃ p∈C, kpair0_sat_l(p,s,F)⟫

set_predicate GhKWPureChoice / ghKWPureChoice_m (w D U S E C F G) in M using Z :=
  ⟪∃ A, GhKWPositive(S,E,C,A) ∧ GhKWDirectUpper(w,D,S,U,A,F,G)⟫

include Z in
theorem gh_kw_positive_stems (S E C : M.Domain) : ∃ A, GhKWPositive (M:=M) S E C A := by
  obtainₛ A,law := ⟪s∈S | ∃ F∈E, ∃ p∈C, kpair0_sat_l(p,s,F)⟫
  exact ⟨A,law⟩

theorem gh_kw_pure_choice_unique {w D U S E C F G H : M.Domain}
    (g : GhKWPureChoice Z w D U S E C F G) (h : GhKWPureChoice Z w D U S E C F H) : G=H := by
  obtain ⟨A,a,g⟩ := g
  obtain ⟨A',a',h⟩ := h
  obtain rfl : A=A' := Z.1.eq_of_same_members A A' fun s => (a s).trans (a' s).symm
  exact gh_kw_direct_upper_unique Z g h

variable {w D U S E P O C A : M.Domain} (f : GhKWFrame Z w D U S E P O)
include f

theorem gh_kw_child_on {s d : M.Domain} (ss : M.mem s S) (dd : M.mem d D) :
    ∃ t, M.mem t S ∧ Fseq_end_d J w t s d := by
  obtain ⟨n,nw,h⟩ := (f.word s).mp ss
  obtain ⟨m,t,mw,ff,ed⟩ := ZF.fseq_end_exists_l J Z f.omega nw h dd
  exact ⟨t,(f.word t).mpr ⟨m,mw,ff⟩,ed⟩

theorem gh_kw_pair_member {p s F : M.Domain} (ss : M.mem s S) (ff : Fn0_d S U F)
    (pair : KPair_d M p s F) : M.mem p P :=
  (f.cond p).mpr ⟨s,ss,F,(f.upper F).mpr (fn0_function_l K ff),pair⟩

theorem gh_kw_below_pair {s F p t G q : M.Domain}
    (sp : KPair_d M p s F) (tq : KPair_d M q t G) (pp : M.mem p P) (qp : M.mem q P)
    (perm : GhKWPermits Z S F s t) (thin : GhKWThins S G F) : Below_d M P O P q p :=
  ⟨qp,fun eq => KP.mem_irrefl_d K P (eq ▸ qp),(f.order.2 q p).mpr
    ⟨qp,pp,(gh_kw_strengthens_pair Z tq sp).mpr ⟨perm,thin⟩⟩⟩

theorem gh_kw_positive_children (read : GhKWPositive S E C A)
    (lower : Lower_d M P O P (fun p => M.mem p C)) :
    ∀ s, M.mem s A → GhKWChildren Z w U A s := by
  intro s sa
  obtain ⟨ss,F,fe,p,pc,sp⟩ := (read s).mp sa
  have ff := fn0_of_function_l K ((f.upper F).mp fe)
  have pp := gh_kw_pair_member Z f ss ff sp
  obtain ⟨B,bu,sb⟩ := ff.2.1 s ss
  refine ⟨B,bu,fun d db => ?_⟩
  obtain ⟨t,ts,ed⟩ := gh_kw_child_on Z f ss (f.filter.1.1 B bu d db)
  obtain ⟨q,tq⟩ := J.total t F
  have qp := gh_kw_pair_member Z f ts ff tq
  have below := gh_kw_below_pair Z f sp tq pp qp (gh_kw_append_permitted Z ff sb db ed) (gh_kw_thins_refl Z ff)
  exact ⟨t,(read t).mpr ⟨ts,F,fe,q,lower p q pp below pc,tq⟩,ed⟩

theorem gh_kw_missing_extension_safe {V s F p : M.Domain}
    (read : GhKWPositive S E C A) (ker : GhKWKernel Z w S U A V)
    (lower : Lower_d M P O P (fun p => M.mem p C))
    (ss : M.mem s S) (ff : Fn0_d S U F) (pair : KPair_d M p s F)
    (no : ¬∃ r, Below_d M P O P r p ∧ M.mem r C) : M.mem s V := by
  have pp := gh_kw_pair_member Z f ss ff pair
  obtainₛ T,reach := ⟪t∈S | GhKWPermits(S,F,s,t)⟫
  apply (ker s).mpr
  refine ⟨T,⟨fun t tt => ((reach t).mp tt).1,?_,?_⟩,(reach s).mpr ⟨ss,gh_kw_permits_refl Z _ _ _⟩⟩
  · intro t tr ta
    obtain ⟨ts,H,he,q,qc,tq⟩ := (read t).mp ta
    have hf := fn0_of_function_l K ((f.upper H).mp he)
    have qp := gh_kw_pair_member Z f ts hf tq
    obtain ⟨G,gf,lowF,lowH,_⟩ := gh_kw_row_meet Z f.filter.1 ff hf
    obtain ⟨r,tr'⟩ := J.total t G
    have rp := gh_kw_pair_member Z f ts gf tr'
    exact no ⟨r,gh_kw_below_pair Z f pair tr' pp rp ((reach t).mp tr).2 lowF,
      lower q r qp (gh_kw_below_pair Z f tq tr' qp rp (gh_kw_permits_refl Z _ _ _) lowH) qc⟩
  · intro t tr
    obtain ⟨ts,st⟩ := (reach t).mp tr
    obtain ⟨B,bu,tB⟩ := ff.2.1 t ts
    refine ⟨B,bu,fun d db => ?_⟩
    obtain ⟨r,rs,edge⟩ := gh_kw_child_on Z f ts (f.filter.1.1 B bu d db)
    refine ⟨r,(reach r).mpr ⟨rs,gh_kw_permits_trans Z f.omega f.word ts rs ff
      (gh_kw_thins_refl Z ff) st (gh_kw_append_permitted Z ff tB db edge)⟩,edge⟩

theorem gh_kw_decide_regular {s F p : M.Domain}
    (reg : Regular_d M P O P (fun r => M.mem r C)) (ss : M.mem s S) (ff : Fn0_d S U F)
    (pair : KPair_d M p s F) :
    ∃ G r, GhKWPureChoice Z w D U S E C F G ∧ Fn0_d S U G ∧ KPair_d M r s G ∧
      Below_d M P O P r p ∧ (M.mem r C ∨ Neg_d M P O P (fun q => M.mem q C) r) := by
  obtain ⟨A,read⟩ := gh_kw_positive_stems Z S E C
  obtain ⟨G,V,g,gf,thin,ker,colors⟩ := gh_kw_canonical_shrink Z f.omega f.word f.filter
    (gh_kw_positive_children Z f read reg.1) ff
  obtain ⟨r,rr⟩ := J.total s G
  have rp := gh_kw_pair_member Z f ss gf rr
  have pp := gh_kw_pair_member Z f ss ff pair
  have below := gh_kw_below_pair Z f pair rr pp rp (gh_kw_permits_refl Z _ _ _) thin
  obtainₛ W,wr := ⟪t∈S | (t∈V ↔ s∈V)⟫
  have path (t) (ts : M.mem t S) (st : GhKWPermits Z S G s t) : M.mem t V ↔ M.mem s V := by
    apply ((wr t).mp ?_).2
    apply gh_kw_all_permitted Z f.omega f.word gf ss ((wr s).mpr ⟨ss,Iff.rfl⟩) _ t ts st
    intro h B d v hw hb db edge
    obtain ⟨hs,relation⟩ := (wr h).mp hw
    obtain ⟨v',vs,ed⟩ := gh_kw_child_on Z f hs (f.filter.1.1 B (gf.bound_l hb).2 d db)
    obtain rfl := fseq_end_rebuild_l J Z.1 ed edge
    exact (wr v').mpr ⟨vs,(colors h B d v' hb db edge).symm.trans relation⟩
  refine ⟨G,r,⟨A,read,g⟩,gf,rr,below,?_⟩
  by_cases sv : M.mem s V
  · right
    intro q qr qc
    obtain ⟨t,ts,H,he,tq⟩ := (f.cond q).mp qr.1
    have perm := ((gh_kw_strengthens_pair Z tq rr).mp ((f.order.2 q r).mp qr.2.2).2.2).1
    exact (gh_kw_kernel_safe Z ker).2.1 t ((path t ts perm).mpr sv) ((read t).mpr ⟨ts,H,he,q,qc,tq⟩)
  · left
    apply reg.2 r rp below.2.1
    intro q qr
    obtain ⟨t,ts,H,he,tq⟩ := (f.cond q).mp qr.1
    have perm := ((gh_kw_strengthens_pair Z tq rr).mp ((f.order.2 q r).mp qr.2.2).2.2).1
    exact Classical.byContradiction fun no => sv ((path t ts perm).mp
      (gh_kw_missing_extension_safe Z f read ker reg.1 ts (fn0_of_function_l K ((f.upper H).mp he)) tq no))

theorem gh_kw_prikry_decision {a n : Nat} {s F p : M.Domain}
    (φ : Formula a n) (closed : φ.FreeClosed) (ρ : Env M n)
    (names : ∀ i, Name_d M P (ρ.bound i)) (ss : M.mem s S) (ff : Fn0_d S U F) (pair : KPair_d M p s F) :
    ∃ C G r, (∀ q, M.mem q C ↔ M.mem q P ∧ Forces_d M P O P φ ρ q) ∧
      GhKWPureChoice Z w D U S E C F G ∧ Fn0_d S U G ∧ KPair_d M r s G ∧ Below_d M P O P r p ∧
      (Forces_d M P O P φ ρ r ∨ Forces_d M P O P (.neg φ) ρ r) := by
  obtain ⟨C,law⟩ := defined_set_l M Z (forces_defined_l M P O P φ closed ρ) P
  have raw := forces_closed_regular_l f.preorder Z φ closed ρ names
  have reg : Regular_d M P O P (fun q => M.mem q C) := ⟨
    fun p q pp qp pc => (law q).mpr ⟨qp.1,raw.1 p q pp qp ((law p).mp pc).2⟩,
    fun p pp pn dense => (law p).mpr ⟨pp,raw.2 p pp pn (fun q qp => by
      obtain ⟨r,rq,rc⟩ := dense q qp
      exact ⟨r,rq,((law r).mp rc).2⟩)⟩⟩
  obtain ⟨G,r,choice,gf,rr,below,verdict⟩ := gh_kw_decide_regular Z f reg ss ff pair
  exact ⟨C,G,r,law,choice,gf,rr,below,verdict.imp (fun m => ((law r).mp m).2)
    (fun h => (forces_neg_l (M:=M) (B:=P) (R:=O) (z:=P) Z.1 φ ρ r).mpr
      (fun q qr yes => h q qr ((law q).mpr ⟨qr.1,yes⟩)))⟩

#print axioms gh_kw_missing_extension_safe
#print axioms gh_kw_decide_regular
#print axioms gh_kw_prikry_decision
end UltimateL.Intro.RankMarker
