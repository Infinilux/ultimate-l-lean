import UltimateL_WoodinIssue30ConditionSplit
/-!
# Inverting the tail of an internal ordinary-collapse automorphism

The inverse step uses that the *image* of every high singleton is
still a high singleton, by the cardinal calculation. No pointwise
stability of the original automorphism is assumed.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66.Symmetric
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable {w δ K P R F i j x y p q a b d c κ A B S : M.Domain}

variable {s t r u v : M.Domain}

variable (L : Levy Z w δ K P R) (hw : M.IsOmega w) (od : M.IsOrdinal δ)
    (small : Levy Z w κ A B S) (card : M.IsCardinal I κ)
    (kd : M.mem κ δ)

set_predicate TailGraph / tailGraph_m (A F p s) in M using Z.1 :=
  ⟪∃ q, entry_sat_l(p,q,F) ∧ Mix(A,p,q,s)⟫

include Z L

theorem TailGraph.mono (auto : Aut_d M P R P F)
    (hs : M.mem s P) (g : TailGraph (M:=M) A F p s) (h : TailGraph (M:=M) A F u v)
    (sub : M.MemberSubset p u) : M.MemberSubset s v := by
  obtain ⟨q,pq,one⟩ := g
  obtain ⟨r,ur,two⟩ := h
  have up := (L.order u p).mpr ⟨(auto.domain _ _ ur).1,(auto.domain _ _ pq).1,sub⟩
  have qr := ((L.order r q).mp ((auto.order _ _ _ _ ur pq).mp up)).2.2
  exact Mix.mono Z L hs one two sub qr

theorem TailGraph.unique (auto : Aut_d M P R P F) (hs : M.mem s P) (ht : M.mem t P)
    (g : TailGraph (M:=M) A F p s) (h : TailGraph (M:=M) A F p t) : s = t :=
  Z.1.eq_of_same_members s t (fun d => ⟨TailGraph.mono Z L auto hs g h (fun _ z => z) d,
    TailGraph.mono Z L auto ht h g (fun _ z => z) d⟩)

include hw od small card kd

theorem high_image (auto : Aut_d M P R P F) (pq : Entry_d M p q F)
    (rs : Entry_d M r s F)
    (agree : ∀ j y, ¬ M.mem j A → Entry_d M j y q → Entry_d M j y s)
    (high : ¬ M.mem i A) (e : Entry_d M i x p) : Entry_d M i x r := by
  obtain ⟨a,ha,one,sub⟩ := at_entry Z L (auto.domain _ _ pq).1 e
  obtain ⟨b,ab⟩ := auto.total _ ha
  have hb := (auto.domain _ _ ab).2
  obtain ⟨j,y,two⟩ := mapped_point Z L auto ab one
  have h : ¬ M.mem j A := fun low => high ((at_point Z L small card ha one).mp
    ((prefix_stable Z L hw od small card kd auto ab).mpr
      ((at_point Z L small card hb two).mpr low)))
  have pa := (L.order _ _).mpr ⟨(auto.domain _ _ pq).1,ha,sub⟩
  have bq := ((L.order _ _).mp ((auto.order _ _ _ _ pq ab).mp pa)).2.2
  have bs := two.extends Z (agree j y h (entry_sub bq (two.entry Z)))
  have sb := (L.order _ _).mpr ⟨(auto.domain _ _ rs).2,hb,bs⟩
  have ar := ((L.order _ _).mp ((auto.order _ _ _ _ rs ab).mpr sb)).2.2
  exact entry_sub ar (one.entry Z)

theorem TailGraph.reverse {G : M.Domain} (auto : Aut_d M P R P F)
    (back : ∀ p q, Entry_d M p q G ↔ Entry_d M q p F)
    (hs : M.mem s P) (g : TailGraph (M:=M) A F p s) :
    TailGraph (M:=M) A G s p := by
  obtain ⟨q,pq,mix⟩ := g
  obtain ⟨r,rs⟩ := auto.onto _ hs
  have high j y (h : ¬ M.mem j A) : Entry_d M j y q ↔ Entry_d M j y s :=
    ⟨fun e => (mix j y).mpr (.inr ⟨h,e⟩),
      fun e => ((mix j y).mp e).elim (fun t => (h t.1).elim) And.right⟩
  refine ⟨r,(back s r).mpr rs,?_⟩
  intro i x
  by_cases hi : M.mem i A
  · exact ⟨fun e => .inl ⟨hi,(mix i x).mpr (.inl ⟨hi,e⟩)⟩,
      fun z => z.elim (fun t => ((mix i x).mp t.2).elim And.right
        (fun u => (u.1 hi).elim)) (fun t => (t.1 hi).elim)⟩
  · have fwd := high_image Z L hw od small card kd auto pq rs
      (fun j y h => (high j y h).mp) hi (x:=x)
    have rev := high_image Z L hw od small card kd auto rs pq
      (fun j y h => (high j y h).mpr) hi (x:=x)
    exact ⟨fun e => .inr ⟨hi,fwd e⟩,fun z => z.elim (fun t => (hi t.1).elim)
      (fun t => rev t.2)⟩

#print axioms TailGraph.reverse
end UltimateL.Intro.WeakCollapse.Steel66.Symmetric
