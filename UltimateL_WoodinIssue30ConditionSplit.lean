import UltimateL_WoodinIssue30OriginalGeneric
/-!
# Literal splitting of a finite partial-function condition

Keep precisely the coordinates in A from p, and the other coordinates
from q. This is done internally, also for nonstandard finite graphs.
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

set_predicate Mix / mix_m (A p q t) in M using Z.1 :=
  ⟪∀ i x, entry_sat_l(i,x,t) ↔
    (i ∈ A ∧ entry_sat_l(i,x,p)) ∨ (¬ i ∈ A ∧ entry_sat_l(i,x,q))⟫

include Z

omit Z in
theorem entry_sub (h : M.MemberSubset p q) (e : Entry_d M i x p) : Entry_d M i x q := by
  obtain ⟨z,pair,hz⟩ := e
  exact ⟨z,pair,h _ hz⟩

theorem sub_entries (rel : M.IsSetRelation I p)
    (move : ∀ i x, Entry_d M i x p → Entry_d M i x q) : M.MemberSubset p q := by
  intro d hd
  obtain ⟨i,x,pair⟩ := rel d hd
  obtain ⟨e,ex,eq⟩ := move i x ⟨d,pair,hd⟩
  exact kpair_unique_l M Z.1 ex pair ▸ eq

theorem restrict_sub (cut : M.IsRestrictionOf I s p A) : M.MemberSubset s p :=
  sub_entries Z cut.1 (fun i x e => ((cut.2 i x).mp e).2)

include L

theorem mix_exists (hw : M.IsOmega w) (hp : M.mem p P) (hq : M.mem q P) (A : M.Domain) :
    ∃ t, M.mem t P ∧ Mix (M:=M) A p q t := by
  obtainₛ D,dom := ⟪i ∈ K | ¬ i ∈ A⟫
  obtain ⟨l,lc⟩ := ZF.exists_restriction Z I p A
  obtain ⟨r,rc⟩ := ZF.exists_restriction Z I q D
  have hl := shrink Z L hp (restrict_sub Z lc)
  have hr := shrink Z L hq (restrict_sub Z rc)
  have agree : Agree_d I l r := by
    intro i x y ix iy
    exact (((dom i).mp ((rc.2 i y).mp iy).1).2 ((lc.2 i x).mp ix).1).elim
  obtain ⟨u,fu,lu,ru⟩ := ZF.fn_union_l I Z hw ((L.conditions l).mp hl).1
    ((L.conditions r).mp hr).1 agree
  obtainₛ t,h := ⟪l ∪ r⟫
  have sub : M.MemberSubset t u := fun d hd => ((h d).mp hd).elim (lu d) (ru d)
  have edge i x : Entry_d M i x t ↔ Entry_d M i x l ∨ Entry_d M i x r := by
    constructor
    · rintro ⟨d,pair,hd⟩
      exact ((h d).mp hd).elim (fun ld => .inl ⟨d,pair,ld⟩) (fun rd => .inr ⟨d,pair,rd⟩)
    · rintro (⟨d,pair,ld⟩|⟨d,pair,rd⟩)
      · exact ⟨d,pair,(h d).mpr (.inl ld)⟩
      · exact ⟨d,pair,(h d).mpr (.inr rd)⟩
  refine ⟨t,(L.conditions t).mpr ⟨⟨pfn_subset_l I fu.1 sub,ZF.finite_subset_l I Z fu.2 sub⟩,
    fun i x e => ((edge i x).mp e).elim (((L.conditions l).mp hl).2 i x)
      (((L.conditions r).mp hr).2 i x)⟩,?_⟩
  intro i x
  apply (edge i x).trans
  refine or_congr (lc.2 i x) ((rc.2 i x).trans ?_)
  exact ⟨fun h => ⟨((dom i).mp h.1).2,h.2⟩,
    fun h => ⟨(dom i).mpr ⟨(((L.conditions q).mp hq).1.1.2 i x h.2).1,h.1⟩,h.2⟩⟩

theorem Mix.mono (ht : M.mem t P)
    (h : Mix (M:=M) A p q t) (g : Mix (M:=M) A u v s)
    (pu : M.MemberSubset p u) (qv : M.MemberSubset q v) : M.MemberSubset t s := by
  apply sub_entries Z ((L.conditions t).mp ht).1.1.1.1
  intro i x e
  apply (g i x).mpr
  exact ((h i x).mp e).elim (fun z => .inl ⟨z.1,entry_sub pu z.2⟩)
    (fun z => .inr ⟨z.1,entry_sub qv z.2⟩)

include small card

theorem in_prefix (hp : M.mem p P) :
    M.mem p B ↔ ∀ i x, Entry_d M i x p → M.mem i A := by
  constructor
  · exact fun hb i x ix => (((small.conditions p).mp hb).1.1.2 i x ix).1
  · intro inside
    obtain ⟨fn,values⟩ := (L.conditions p).mp hp
    have bounded : LevyValues w κ p := by
      intro i x ix
      obtain ⟨a,_,n,nw,ia,xa⟩ := values i x ix
      obtain ⟨c,ck,_,_,ic⟩ := (small.positions i).mp (inside i x ix)
      exact ⟨a,(I.injective ic ia).1 ▸ ck,n,nw,ia,xa⟩
    refine (small.conditions p).mpr ⟨⟨⟨fn.1.1,?_⟩,fn.2⟩,bounded⟩
    intro i x ix
    obtain ⟨a,ak,_,_,_,xa⟩ := bounded i x ix
    exact ⟨inside i x ix,card.1.transitive _ ak _ xa⟩

theorem cut_mem (hp : M.mem p P) (cut : M.IsRestrictionOf I s p A) : M.mem s B :=
  (in_prefix Z L small card (shrink Z L hp (restrict_sub Z cut))).mpr
    (fun i x ix => ((cut.2 i x).mp ix).1)

theorem at_point (hp : M.mem p P) (h : Point (M:=M) i x p) :
    M.mem p B ↔ M.mem i A := by
  apply (in_prefix Z L small card hp).trans
  exact ⟨fun f => f i x (h.entry Z),fun hi j y jy => (h.read Z jy).1 ▸ hi⟩

#print axioms mix_exists
#print axioms Mix.mono
end UltimateL.Intro.WeakCollapse.Steel66.Symmetric
