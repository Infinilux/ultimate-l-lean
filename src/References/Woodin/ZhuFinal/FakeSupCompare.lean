import FakeSupResponse
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

/-- The fake-sup preorder compares actual ordinal-valued Baire functions
via nonexpansive responses. Strict comparison uses the opposite player's
one-step-delay response, not a mere comparison of suprema. -/
set_predicate FakeSupLe / fakeSupLe_m (w R a A B) in M using Z,J :=
  ⟪∃ f, GhNoDelay(w,R,f) ∧
    ∀ x ∈ R,∀ y ∈ R,∀ i ∈ a,∀ j ∈ a,
      rd_entry0_sat_l(x,y,f) → rd_entry0_sat_l(x,i,A) → rd_entry0_sat_l(y,j,B) →
      (i=j ∨ i∈j)⟫

set_predicate FakeSupStrict / fakeSupStrict_m (w R a A B) in M using Z,J :=
  ⟪FakeSupLe(w,R,a,A,B) ∧ ¬FakeSupLe(w,R,a,B,A)⟫
set_predicate FakeSupDefeat / fakeSupDefeat_m (w R a A B f) in M using Z,J :=
  ⟪GhOneDelay(w,R,f) ∧
    ∀ x ∈ R,∀ y ∈ R,∀ i ∈ a,∀ j ∈ a,
      rd_entry0_sat_l(x,y,f) → rd_entry0_sat_l(x,i,A) → rd_entry0_sat_l(y,j,B) →
      i∈j⟫

theorem no_delay_of_one_delay {w R f : M.Domain} (real : Baire_d J w R)
    (slow : GhOneDelay Z w R f) : GhNoDelay Z w R f := by
  refine ⟨slow.1,?_⟩
  intro p pw x xr x' x'r y yr y' y'r xy x'y' near
  obtain ⟨q,pq,qw⟩ := real.1.1.2 p pw
  have next := slow.2 p pw q qw pq x xr x' x'r y yr y' y'r xy x'y' near
  exact fun i ip a ia => next i ((pq i).mpr (.inl ip)) a ia

theorem fake_sup_identity {w R a A : M.Domain} (_real : Baire_d J w R)
    (af : M.IsSetFunctionFromTo J A R a) :
    FakeSupLe Z w R a A A := by
  obtainₛ (point) f,ff,fr := ⟪x∈R ↦ y∈R | y=x⟫ using J
  refine ⟨f,⟨ff,?_⟩,?_⟩
  · intro p _ x _ x' _ y _ y' _ xy x'y' near
    exact ((fr x y).mp xy).2.symm ▸ ((fr x' y').mp x'y').2.symm ▸ near
  · intro x _ y _ i _ j _ xy xi yj
    exact .inl (fun z => (af.1.2 x i j xi (((fr x y).mp xy).2 ▸ yj)) ▸ Iff.rfl)

theorem fake_sup_trans {w R a A B C : M.Domain}
    (oa : M.IsOrdinal a)
    (bf : M.IsSetFunctionFromTo J B R a)
    (ab : FakeSupLe Z w R a A B) (bc : FakeSupLe Z w R a B C) :
    FakeSupLe Z w R a A C := by
  obtain ⟨f,fn,fl⟩ := ab
  obtain ⟨g,gn,gl⟩ := bc
  obtain ⟨h,hf,read⟩ := ZF.exists_compositionFunction Z J fn.1 gn.1
  refine ⟨h,⟨hf,?_⟩,?_⟩
  · intro p pw x xr x' x'r z zr z' z'r xz x'z' near
    obtain ⟨_,y,xy,yz⟩ := (read x z).mp xz
    obtain ⟨_,y',x'y',y'z'⟩ := (read x' z').mp x'z'
    have yr := fn.1.output_mem_of_pairMember xy
    have y'r := fn.1.output_mem_of_pairMember x'y'
    exact gn.2 p pw y yr y' y'r z zr z' z'r yz y'z'
      (fn.2 p pw x xr x' x'r y yr y' y'r xy x'y' near)
  · intro x xr z zr i ia k ka xz xi zk
    obtain ⟨_,y,xy,yz⟩ := (read x z).mp xz
    have yr := fn.1.output_mem_of_pairMember xy
    obtain ⟨j,ja,yj⟩ := bf.2.2 y yr
    rcases fl x xr y yr i ia j ja xy xi yj with eq|lt
    · exact (Z.1.eq_of_same_members i j eq).symm ▸ gl y yr z zr j ja k ka yz yj zk
    rcases gl y yr z zr j ja k ka yz yj zk with eq|jk
    · exact .inr ((Z.1.eq_of_same_members j k eq) ▸ lt)
    · exact .inr ((oa.mem ka).transitive j jk i lt)

theorem fake_sup_determinacy {w R a A B : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J)
    (oa : M.IsOrdinal a) (af : M.IsSetFunctionFromTo J A R a) (bf : M.IsSetFunctionFromTo J B R a) :
    FakeSupLe Z w R a A B ∨ ∃ f,FakeSupDefeat Z w R a B A f := by
  obtain ⟨T,finite⟩ := ZF.fseq_space_exists_l J Z real.1 w
  obtain ⟨L,H,clock⟩ := gh_clock_exists Z real.1
  obtainₛ P,pay := ⟪r∈R | ∃ x∈R,∃ y∈R,Re_d(L,r,x) ∧ Re_d(H,r,y) ∧
    ∃ i∈a,∃ j∈a,rd_entry0_sat_l(x,i,A) ∧ rd_entry0_sat_l(y,j,B) ∧ j∈i⟫ using J
  rcases (ad_iff_l J Z.1 real finite).mp ad P (fun r hr=>((pay r).mp hr).1) with
    ⟨σ,fn,win⟩|⟨σ,fn,win⟩
  · obtain ⟨f,_,slow,read⟩ := gh_first_response_one_delay Z real finite clock fn
    refine .inr ⟨f,slow,?_⟩
    intro y _ x _ j _ i _ yx yj xi
    obtain ⟨r,rr,ry,rx,follow⟩ := read y x yx
    obtain ⟨_,u,_,v,_,ru,rv,i',_,j',_,ui',vj',lt⟩ := (pay r).mp (win r rr follow)
    obtain rfl := re_unique_l J Z.1 ru rx
    obtain rfl := re_unique_l J Z.1 rv ry
    exact (af.1.2 _ _ _ ui' xi) ▸ (bf.1.2 _ _ _ vj' yj) ▸ lt
  · obtain ⟨f,_,nd,read⟩ := second_response_no_delay Z real finite clock fn
    refine .inl ⟨f,nd,?_⟩
    intro x xr y yr i ia j ja xy xi yj
    obtain ⟨r,rr,rx,ry,follow⟩ := read x y xy
    exact (KP.ordinal_trichotomy_l K (oa.mem ia) (oa.mem ja)).elim (fun eq=>.inl (fun _=>eq ▸ Iff.rfl)) fun h=>
      h.elim Or.inr fun ji=>(win r rr follow ((pay r).mpr ⟨rr,x,xr,y,yr,rx,ry,i,ia,j,ja,xi,yj,ji⟩)).elim

theorem fake_sup_total {w R a A B : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J)
    (oa : M.IsOrdinal a) (af : M.IsSetFunctionFromTo J A R a) (bf : M.IsSetFunctionFromTo J B R a) :
    FakeSupLe Z w R a A B ∨ FakeSupLe Z w R a B A := by
  rcases fake_sup_determinacy Z real ad oa af bf with ab|⟨f,slow,law⟩
  · exact .inl ab
  · exact .inr ⟨f,no_delay_of_one_delay Z real slow,
      fun x xr y yr i ia j ja xy xi yj=>.inr (law x xr y yr i ia j ja xy xi yj)⟩

theorem fake_sup_strict_delay {w R a A B : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J)
    (oa : M.IsOrdinal a) (af : M.IsSetFunctionFromTo J A R a) (bf : M.IsSetFunctionFromTo J B R a)
    (strict : FakeSupStrict Z w R a B A) :
    ∃ f,FakeSupDefeat Z w R a B A f :=
  (fake_sup_determinacy Z real ad oa af bf).resolve_left strict.2

#print axioms fake_sup_total
#print axioms fake_sup_strict_delay
end UltimateL.RouteUniform
