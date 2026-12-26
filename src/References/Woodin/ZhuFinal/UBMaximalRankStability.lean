import UBMaximalGenericFixedRank
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2400000

structure VpRankTable (R S γ F I δ k : M.Domain) : Prop where
  space : M.IsFunctionSpace J F R γ
  ordinal : M.IsOrdinal δ
  inv : ∀ f,M.mem f I ↔ M.mem f F ∧ VpInvariant (M:=M) S f
  fn : M.IsSetFunctionFromTo J k I δ
  onto : M.IsSetSurjectiveOnto J k I δ
  read : ∀ f g a b,Rd_entry_d f a k → Rd_entry_d g b k →
    (a=b ↔ VpInvEq (M:=M) R S f g) ∧ (M.mem a b ↔ VpInvLt (M:=M) R S f g)

theorem vp_rank_table_exists {w R S F γ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (space : M.IsFunctionSpace J F R γ) (ord : M.IsOrdinal γ) (ne : ∃ o,M.mem o γ) :
    ∃ I δ k,VpRankTable Z R S γ F I δ k := by
  obtain ⟨I,δ,k,od,inv,fn,onto,read⟩ := vp_invariant_rank_onto Z real ad dc space ord ne
  exact ⟨I,δ,k,⟨space,od,inv,fn,onto,read⟩⟩

/-- A true invariant ordinal function can be truncated outside a
smaller ordinal without changing its values on the smaller domain. -/
theorem vp_invariant_truncate {R S γ η g o : M.Domain}
    (gf : M.IsSetFunctionFromTo J g R η) (gi : VpInvariant (M:=M) S g)
    (og : M.mem o γ) :
    ∃ h,M.IsSetFunctionFromTo J h R γ ∧ VpInvariant (M:=M) S h ∧
      ∀ x a,Rd_entry_d x a g → M.mem a γ → Rd_entry_d x a h := by
  obtainₛ (point) h,hf,hr := ⟪x ∈ R ↦ a ∈ γ |
    (a ∈ γ ∧ rd_entry0_sat_l(x,a,g)) ∨
      (a = o ∧ ∃ b,rd_entry0_sat_l(x,b,g) ∧ b ∉ γ)⟫ using J
  case value =>
    intro x xr
    obtain ⟨b,bη,xb⟩ := gf.2.2 x xr
    by_cases bg : M.mem b γ
    · refine ⟨b,bg,.inl ⟨bg,xb⟩,?_⟩
      rintro a (⟨ag,xa⟩|⟨ao,c,xc,cg⟩)
      · exact gf.1.2 x b a xb xa
      · exact (cg (gf.1.2 x b c xb xc ▸ bg)).elim
    · refine ⟨o,og,.inr ⟨rfl,b,xb,bg⟩,?_⟩
      rintro a (⟨ag,xa⟩|⟨ao,_,_,_⟩)
      · exact (bg (gf.1.2 x a b xa xb ▸ ag)).elim
      · exact ao.symm
  have same x a (xa : Rd_entry_d x a g) (ag : M.mem a γ) : Rd_entry_d x a h :=
    (hr x a).mpr ⟨gf.input_mem_of_pairMember xa,.inl ⟨ag,xa⟩⟩
  refine ⟨h,hf,?_,same⟩
  intro x y a b xa yb xy
  obtain ⟨_,vx⟩ := (hr x a).mp xa
  obtain ⟨_,vy⟩ := (hr y b).mp yb
  rcases vx with ⟨ag,xa'⟩|⟨ao,c,xc,cg⟩
  · rcases vy with ⟨bg,yb'⟩|⟨bo,d,yd,dg⟩
    · exact gi x y a b xa' yb' xy
    · exact (dg (Z.1.eq_of_same_members _ _ (gi x y a d xa' yd xy) ▸ ag)).elim
  · rcases vy with ⟨bg,yb'⟩|⟨bo,d,yd,dg⟩
    · exact (cg ((Z.1.eq_of_same_members _ _ (gi x y c b xc yb' xy)).symm ▸ bg)).elim
    · exact ao ▸ bo ▸ fun _=>Iff.rfl

/-- Every large-rank predecessor of a small ordinal section has a
small representative, with identical rank witnessed on a true cone. -/
theorem vp_truncate_predecessor {R S γ η f g o : M.Domain}
    (og : M.mem o γ) (ord : M.IsOrdinal γ)
    (ff : M.IsSetFunctionFromTo J f R γ)
    (gf : M.IsSetFunctionFromTo J g R η) (gi : VpInvariant (M:=M) S g)
    (lt : VpInvLt (M:=M) R S g f) :
    ∃ h,M.IsSetFunctionFromTo J h R γ ∧ VpInvariant (M:=M) S h ∧
      VpInvEq (M:=M) R S g h ∧ VpInvLt (M:=M) R S h f := by
  obtain ⟨h,hf,hi,tr⟩ := vp_invariant_truncate Z gf gi og
  obtain ⟨c,cr,cone⟩ := lt
  refine ⟨h,hf,hi,⟨c,cr,?_⟩,⟨c,cr,?_⟩⟩
  · intro x xr cx
    obtain ⟨a,b,xa,xb,ab⟩ := cone x xr cx
    have ag := ord.transitive b (ff.output_mem_of_pairMember xb) a ab
    exact ⟨a,a,xa,tr x a xa ag,fun _=>Iff.rfl⟩
  · intro x xr cx
    obtain ⟨a,b,xa,xb,ab⟩ := cone x xr cx
    have ag := ord.transitive b (ff.output_mem_of_pairMember xb) a ab
    exact ⟨a,b,tr x a xa ag,xb,ab⟩

/-- Enlarging the ordinal alphabet does not move any old rank.
We explicitly exclude new predecessors by truncating a large section
on the witnessing cone, then use internal minimal disagreement. -/
theorem vp_rank_stability {R S γ η F G I I' δ δ' k k' : M.Domain}
    (og : ∃ o,M.mem o γ) (ord : M.IsOrdinal γ)
    (sub : M.MemberSubset γ η)
    (small : VpRankTable Z R S γ F I δ k)
    (large : VpRankTable Z R S η G I' δ' k') :
    M.MemberSubset δ δ' ∧ M.MemberSubset I I' ∧
      ∀ f a b,Rd_entry_d f a k → Rd_entry_d f b k' → a=b := by
  have sf {f : M.Domain} (fi : M.mem f I) := (small.space f).mp ((small.inv f).mp fi).1
  have lf {f : M.Domain} (fi : M.mem f I') := (large.space f).mp ((large.inv f).mp fi).1
  have si : M.MemberSubset I I' := by
    intro f fi
    have ffn := sf fi
    have bigfn : M.IsSetFunctionFromTo J f R η := ⟨ffn.1,ffn.2.1,
      fun x xr=>((ffn.2.2 x xr).imp fun v h=>⟨sub v h.1,h.2⟩)⟩
    exact (large.inv f).mpr ⟨(large.space f).mpr bigfn,((small.inv f).mp fi).2⟩
  obtainₛ Bad,br := ⟪a ∈ δ | ∃ f ∈ I,rd_entry0_sat_l(f,a,k) ∧
    ∃ b,rd_entry0_sat_l(f,b,k') ∧ a ≠ b⟫
  have same : ∀ f a b,Rd_entry_d f a k → Rd_entry_d f b k' → a=b := by
    by_cases non : ∃ a,M.mem a Bad
    · obtain ⟨a,ab,min⟩ := KP.mem_minimal_exists_d K non
      obtain ⟨aδ,f,fi,fa,b,fb,ne⟩ := (br a).mp ab
      have bδ := large.fn.output_mem_of_pairMember fb
      apply False.elim
      apply ne
      apply Z.1.eq_of_same_members
      intro v
      constructor
      · intro va
        obtain ⟨g,gi,gv⟩ := small.onto v (small.ordinal.transitive a aδ v va)
        obtain ⟨u,uδ,gu⟩ := large.fn.2.2 g (si g gi)
        have lt := (small.read g f v a gv fa).2.mp va
        have ub := (large.read g f u b gu fb).2.mpr lt
        have eq : v=u := Classical.byContradiction fun no=>
          min v ((br v).mpr ⟨small.ordinal.transitive a aδ v va,g,gi,gv,u,gu,no⟩) va
        exact eq.symm ▸ ub
      · intro vb
        obtain ⟨g,gi,gv⟩ := large.onto v (large.ordinal.transitive b bδ v vb)
        have lt := (large.read g f v b gv fb).2.mp vb
        obtain ⟨o,og⟩ := og
        obtain ⟨h,hf,hi,eq,lt'⟩ := vp_truncate_predecessor Z og ord (sf fi) (lf gi) ((large.inv g).mp gi).2 lt
        have hI := (small.inv h).mpr ⟨(small.space h).mpr hf,hi⟩
        obtain ⟨u,uδ,hu⟩ := small.fn.2.2 h hI
        obtain ⟨v',v'δ,hv'⟩ := large.fn.2.2 h (si h hI)
        have veq := (large.read g h v v' gv hv').1.mpr eq
        have ua := (small.read h f u a hu fa).2.mpr lt'
        have uv : u=v := Classical.byContradiction fun no=>
          min u ((br u).mpr ⟨uδ,h,hI,hu,v,veq.symm ▸ hv',no⟩) ua
        exact uv ▸ ua
    · intro f a b fa fb
      exact Classical.byContradiction fun no=>non ⟨a,(br a).mpr
        ⟨small.fn.output_mem_of_pairMember fa,f,small.fn.input_mem_of_pairMember fa,fa,b,fb,no⟩⟩
  refine ⟨?_,si,same⟩
  intro a aδ
  obtain ⟨f,fi,fa⟩ := small.onto a aδ
  obtain ⟨b,bδ,fb⟩ := large.fn.2.2 f (si f fi)
  exact (same f a b fa fb).symm ▸ bδ

#print axioms vp_rank_stability
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
