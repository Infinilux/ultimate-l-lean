import UltimateL_WoodinIssue30Chronology
/-!
# Issue 30: unions of internally cofinal graphs

The lengths need only be cofinal in the model's own omega. In
particular, no externally chosen sequence of cuts is unioned.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


include Z in
theorem issue30_nat_sub {w i j : M.Domain} (hw : M.IsOmega w)
    (hi : M.mem i w) (hj : M.mem j w) : M.MemberSubset i j ∨ M.MemberSubset j i := by
  rcases (hw.isOrdinal (ZF.modelsKP Z)).compare_eq_l Z.1 hi hj with eq | lt | gt
  · exact .inl (eq ▸ fun _ h => h)
  · exact .inl (((hw.isOrdinal (ZF.modelsKP Z)).mem hj).transitive i lt)
  · exact .inr (((hw.isOrdinal (ZF.modelsKP Z)).mem hi).transitive j gt)

include Z in
theorem issue30_nat_join {w i j : M.Domain} (hw : M.IsOmega w)
    (hi : M.mem i w) (hj : M.mem j w) : ∃ k, M.mem k w ∧
    ∀ n, M.mem n w → M.mem k n → M.mem i n ∧ M.mem j n := by
  rcases (hw.isOrdinal (ZF.modelsKP Z)).compare_eq_l Z.1 hi hj with eq | lt | gt
  · exact ⟨i,hi,fun _ _ h => ⟨h,eq ▸ h⟩⟩
  · exact ⟨j,hj,fun _ hn h => ⟨((hw.isOrdinal (ZF.modelsKP Z)).mem hn).transitive j h i lt,h⟩⟩
  · exact ⟨i,hi,fun _ hn h => ⟨h,((hw.isOrdinal (ZF.modelsKP Z)).mem hn).transitive i h j gt⟩⟩

theorem issue30_entry_sub {t s i y : M.Domain} (sub : M.MemberSubset t s)
    (hit : Entry_d M i y t) : Entry_d M i y s := by
  obtain ⟨p,k,pt⟩ := hit
  exact ⟨p,k,sub p pt⟩

theorem issue30_glue_graphs {w H : M.Domain} (hw : M.IsOmega w)
    (member : ∀ n t, Entry_d M n t H → M.mem n w ∧ Structure.IsSetFunction I t ∧
      Structure.IsDomainOf I n t)
    (high : ∀ i, M.mem i w → ∃ n t, M.mem i n ∧ Entry_d M n t H)
    (grow : ∀ n t m s, Entry_d M n t H → Entry_d M m s H → M.MemberSubset n m →
      M.MemberSubset t s) :
    ∃ h, Structure.IsSetFunction I h ∧ Structure.IsDomainOf I w h ∧
      (∀ i y, Entry_d M i y h ↔ ∃ n t, Entry_d M n t H ∧ Entry_d M i y t) ∧
      ∀ n t, Entry_d M n t H → Structure.IsRestrictionOf I t h n := by
  obtainₛ U, un := ⟪⋃H⟫
  obtainₛ V, vn := ⟪⋃U⟫
  obtainₛ W, wn := ⟪⋃V⟫
  obtainₛ h, read := ⟪p ∈ W | ∃ n t, entry_sat_l(n,t,H) ∧ p ∈ t⟫
  have rh (p) : M.mem p h ↔ ∃ n t, Entry_d M n t H ∧ M.mem p t := by
    refine ⟨fun ph => ((read p).mp ph).2,fun data => (read p).mpr ⟨?_,data⟩⟩
    obtain ⟨n,t,⟨q,⟨a,b,_,pair,outer⟩,qh⟩,pt⟩ := data
    exact (wn p).mpr ⟨t,(vn t).mpr ⟨b,(un b).mpr ⟨q,qh,(outer b).mpr (.inr rfl)⟩,
      (pair t).mpr (.inr rfl)⟩,pt⟩
  have ent (i y) : Entry_d M i y h ↔ ∃ n t, Entry_d M n t H ∧ Entry_d M i y t := by
    constructor
    · rintro ⟨p,k,ph⟩
      obtain ⟨n,t,nt,pt⟩ := (rh p).mp ph
      exact ⟨n,t,nt,p,k,pt⟩
    · rintro ⟨n,t,nt,p,k,pt⟩
      exact ⟨p,k,(rh p).mpr ⟨n,t,nt,pt⟩⟩
  have fn : Structure.IsSetFunction I h := by
    constructor
    · intro p ph
      obtain ⟨n,t,nt,pt⟩ := (rh p).mp ph
      exact (member n t nt).2.1.1 p pt
    · intro i y z iy iz
      obtain ⟨n,t,nt,ty⟩ := (ent i y).mp iy
      obtain ⟨m,s,ms,sz⟩ := (ent i z).mp iz
      rcases issue30_nat_sub Z hw (member n t nt).1 (member m s ms).1 with nm|mn
      · exact (member m s ms).2.1.2 _ _ _ (issue30_entry_sub (grow _ _ _ _ nt ms nm) ty) sz
      · exact (member n t nt).2.1.2 _ _ _ ty (issue30_entry_sub (grow _ _ _ _ ms nt mn) sz)
  refine ⟨h,fn,?_,ent,?_⟩
  · intro i
    constructor
    · intro iw
      obtain ⟨n,t,ni,nt⟩ := high i iw
      obtain ⟨y,iy⟩ := ((member n t nt).2.2 i).mp ni
      exact ⟨y,(ent i y).mpr ⟨n,t,nt,iy⟩⟩
    · rintro ⟨y,iy⟩
      obtain ⟨n,t,nt,ty⟩ := (ent i y).mp iy
      exact (hw.isOrdinal (ZF.modelsKP Z)).transitive n (member n t nt).1 i
        (((member n t nt).2.2 i).mpr ⟨y,ty⟩)
  · intro n t nt
    refine ⟨(member n t nt).2.1.1,fun i y => ?_⟩
    constructor
    · intro ty
      exact ⟨((member n t nt).2.2 i).mpr ⟨y,ty⟩,(ent i y).mpr ⟨n,t,nt,ty⟩⟩
    · rintro ⟨ni,iy⟩
      obtain ⟨z,tz⟩ := ((member n t nt).2.2 i).mp ni
      obtain rfl := fn.2 i y z iy ((ent i z).mpr ⟨n,t,nt,tz⟩)
      exact tz

theorem issue30_glue_words {w H : M.Domain} (hw : M.IsOmega w) (words : Issue30Words Z w H) :
    ∃ h, Structure.IsSetFunctionFromTo I h w w ∧
      ∀ n t, Entry_d M n t H → Structure.IsRestrictionOf I t h n := by
  obtain ⟨h,fn,dom,read,res⟩ := issue30_glue_graphs Z hw
    (fun n t nt => ⟨(words.member n t nt).1,(words.member n t nt).2.1,(words.member n t nt).2.2.1⟩)
    words.high words.grow
  refine ⟨h,⟨fn,dom,?_⟩,res⟩
  intro i iw
  obtain ⟨n,t,ni,nt⟩ := words.high i iw
  obtain ⟨y,yw,ty⟩ := (words.member n t nt).2.2.2 i ni
  exact ⟨y,yw,(read i y).mpr ⟨n,t,nt,ty⟩⟩

#print axioms issue30_glue_graphs
#print axioms issue30_glue_words
end UltimateL.Intro.WeakCollapse
