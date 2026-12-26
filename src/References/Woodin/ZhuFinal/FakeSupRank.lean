import FakeSupWellFounded
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 6000000

set_predicate FakeSupPredecessors / fakeSupPredecessors_m (w R a P A C) in M using Z,J :=
  ⟪∀ B,B∈C ↔ B∈P ∧ FakeSupStrict(w,R,a,B,A)⟫

/-- The actual ranked quotient, including its internal ordinal order type,
is obtained from predecessor sets (no choices of class representatives). -/
theorem fake_sup_rank {w R a P : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (oa : M.IsOrdinal a) (all : ∀ A,M.mem A P→M.IsSetFunctionFromTo J A R a) :
    ∃ δ f,M.IsOrdinal δ ∧ M.IsSetFunctionFromTo J f P δ ∧
      M.IsSetSurjectiveOnto J f P δ ∧
      ∀ A B i j,Rd_entry_d A i f → Rd_entry_d B j f →
        (FakeSupStrict Z w R a A B ↔ M.mem i j) := by
  have trans {A B C} (aP : M.mem A P) (bP : M.mem B P) :=
    fake_sup_strict_trans Z (w:=w) oa (all B bP) (all A aP) (C:=C)
  have three {A B} (aP : M.mem A P) (bP : M.mem B P) :
      FakeSupStrict Z w R a A B ∨ FakeSupStrict Z w R a B A ∨
      ∀ C,M.mem C P→(FakeSupStrict Z w R a C A ↔ FakeSupStrict Z w R a C B) := by
    by_cases ab : FakeSupLe Z w R a A B
    · by_cases ba : FakeSupLe Z w R a B A
      · refine .inr (.inr (fun C cP=>⟨?_,?_⟩))
        · intro ca
          exact ⟨fake_sup_trans Z oa (all A aP) ca.1 ab,
            fun bc=>ca.2 (fake_sup_trans Z oa (all B bP) ab bc)⟩
        · intro cb
          exact ⟨fake_sup_trans Z oa (all B bP) cb.1 ba,
            fun ac=>cb.2 (fake_sup_trans Z oa (all A aP) ba ac)⟩
      · exact .inl ⟨ab,ba⟩
    · exact .inr (.inl ⟨(fake_sup_total Z real ad oa (all A aP) (all B bP)).resolve_left ab,ab⟩)
  obtain ⟨V,pow⟩ := ZF.exists_powerSet Z P
  obtainₛ (point) F,ff,fr := ⟪A∈P ↦ C∈V | C∈V ∧ FakeSupPredecessors(w,R,a,P,A,C)⟫ using J
  case total =>
    intro A _
    obtainₛ C,law := ⟪B∈P | FakeSupStrict(w,R,a,B,A)⟫
    exact ⟨C,(pow C).mpr (fun B bC=>((law B).mp bC).1),law⟩
  case unique =>
    rintro A _ C E ⟨_,c⟩ ⟨_,e⟩
    exact Z.1.eq_of_same_members C E (fun B=>(c B).trans (e B).symm)
  obtain ⟨Q,ran⟩ := ZF.exists_range_of_setFunction Z J ff.1 ff.2.1
  have reps (x : M.Domain) (hx : M.mem x Q) : ∃ A,M.mem A P ∧ Rd_entry_d A x F := by
    obtain ⟨A,edge⟩ := (ran x).mp hx
    exact ⟨A,ff.input_mem_of_pairMember edge,edge⟩
  have preds {A x : M.Domain} (edge : Rd_entry_d A x F) :
      FakeSupPredecessors Z w R a P A x := ((fr A x).mp edge).2.2
  obtainₛ L,rel,edge := ⟪x, y ∈ Q | x⊆y ∧ ¬ y⊆x⟫ using J
  have forward {A B x y : M.Domain} (fx : Rd_entry_d A x F) (fy : Rd_entry_d B y F)
      (lt : FakeSupStrict Z w R a A B) : Rd_entry_d x y L := by
    refine (edge x y).mpr ⟨(ran x).mpr ⟨A,fx⟩,(ran y).mpr ⟨B,fy⟩,?_,?_⟩
    · intro C cx
      obtain ⟨cP,ca⟩ := (preds fx C).mp cx
      exact (preds fy C).mpr ⟨cP,trans cP (ff.input_mem_of_pairMember fx) ca lt⟩
    · intro no
      have ay := (preds fy A).mpr ⟨ff.input_mem_of_pairMember fx,lt⟩
      obtain ⟨_,a,b⟩ := (preds fx A).mp (no A ay)
      exact b a
  have compare {A B x y : M.Domain} (fx : Rd_entry_d A x F) (fy : Rd_entry_d B y F) :
      FakeSupStrict Z w R a A B ∨ FakeSupStrict Z w R a B A ∨ M.SameMembers x y := by
    rcases three (ff.input_mem_of_pairMember fx) (ff.input_mem_of_pairMember fy) with l|l|same
    · exact .inl l
    · exact .inr (.inl l)
    · exact .inr (.inr (fun C=>(preds fx C).trans ((and_congr_right fun cP=>same C cP).trans (preds fy C).symm)))
  have backward {A B x y : M.Domain} (fx : Rd_entry_d A x F) (fy : Rd_entry_d B y F)
      (xy : Rd_entry_d x y L) : FakeSupStrict Z w R a A B := by
    rcases compare fx fy with l|l|same
    · exact l
    · exact (((edge y x).mp (forward fy fx l)).2.2.2 ((edge x y).mp xy).2.2.1).elim
    · exact (((edge x y).mp xy).2.2.2 (fun C h=>(same C).mpr h)).elim
  have order : M.IsSetCodedWellOrder J L Q := by
    refine ⟨⟨rel.1,⟨?_,?_⟩,?_⟩,?_⟩
    · intro x _ xx
      exact ((edge x x).mp xx).2.2.2 (fun _ h=>h)
    · intro x hx y hy z hz xy yz
      obtain ⟨A,aP,fx⟩ := reps x hx
      obtain ⟨B,bP,fy⟩ := reps y hy
      obtain ⟨C,_,fz⟩ := reps z hz
      exact forward fx fz (trans aP bP (backward fx fy xy) (backward fy fz yz))
    · intro x hx y hy
      obtain ⟨A,_,fx⟩ := reps x hx
      obtain ⟨B,_,fy⟩ := reps y hy
      rcases compare fx fy with l|l|same
      · exact .inr (.inl (forward fx fy l))
      · exact .inr (.inr (forward fy fx l))
      · exact .inl same
    · rintro S sub ⟨x,hx⟩
      obtainₛ Pull,hit := ⟪A∈P | ∃ c∈S,rd_entry0_sat_l(A,c,F)⟫
      obtain ⟨A,aP,fx⟩ := reps x (sub x hx)
      obtain ⟨B,bPull,min⟩ := fake_sup_minimum Z real ad dc oa (fun A ha=>all A ((hit A).mp ha).1)
        ⟨A,(hit A).mpr ⟨aP,x,hx,fx⟩⟩
      obtain ⟨_,b,bs,fb⟩ := (hit B).mp bPull
      refine ⟨b,bs,?_⟩
      intro y hy
      obtain ⟨C,cP,fy⟩ := reps y (sub y hy)
      rcases compare fb fy with l|l|same
      · exact .inr (forward fb fy l)
      · exact (min C ((hit C).mpr ⟨cP,y,hy,fy⟩) l).elim
      · exact .inl same
  obtain ⟨δ,typ,_⟩ := ZF.wellOrderType_existsUnique Z J order
  have oδ := typ.isOrdinal Z J order
  obtain ⟨j,jc,jr⟩ := typ
  have jf : M.IsSetFunctionFromTo J j Q δ := by
    refine ⟨jc.1,jc.2.1,?_⟩
    intro x hx
    obtain ⟨y,xy⟩ := (jc.2.1 x).mp hx
    exact ⟨y,(jr y).mpr ⟨x,xy⟩,xy⟩
  have fnQ : M.IsSetFunctionFromTo J F P Q := by
    refine ⟨ff.1,ff.2.1,?_⟩
    intro A hA
    obtain ⟨q,_,aq⟩ := ff.2.2 A hA
    exact ⟨q,(ran q).mpr ⟨A,aq⟩,aq⟩
  obtainₛ f,fn,values := ⟪j ∘ F⟫ via fnQ,jf
  refine ⟨δ,f,oδ,fn,?_,?_⟩
  · intro k ka
    obtain ⟨x,xk⟩ := (jr k).mp ka
    obtain ⟨A,aP,fx⟩ := reps x (jf.input_mem_of_pairMember xk)
    exact ⟨A,aP,(values A k).mpr ⟨aP,x,fx,xk⟩⟩
  · intro A B i j ai bj
    obtain ⟨_,x,fx,xi⟩ := (values A i).mp ai
    obtain ⟨_,y,fy,yj⟩ := (values B j).mp bj
    exact (Iff.intro (forward fx fy) (backward fx fy)).trans (jc.relation_iff_mem Z J order xi yj)

#print axioms fake_sup_rank
end UltimateL.RouteUniform
