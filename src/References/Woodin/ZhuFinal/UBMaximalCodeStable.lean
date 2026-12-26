import UBMaximalRankStability
import ColumnVpCodeImage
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
set_option maxHeartbeats 2200000

/-- The image of the fixed ordinal set S is independent of a larger
ordinal alphabet containing S. It is equality of native sets,
not only isomorphism of descriptions. -/
theorem vp_code_image_stable {R S γ η F G I I' δ δ' k k' U U' : M.Domain}
    (og : ∃ o,M.mem o γ) (ord : M.IsOrdinal γ)
    (sub : M.MemberSubset γ η) (sγ : M.MemberSubset S γ)
    (small : VpRankTable Z R S γ F I δ k)
    (large : VpRankTable Z R S η G I' δ' k')
    (ur : VpCodeImage (M:=M) R S I δ k U)
    (ur' : VpCodeImage (M:=M) R S I' δ' k' U') : U=U' := by
  obtain ⟨dsub,isub,rank⟩ := vp_rank_stability Z og ord sub small large
  apply Z.1.eq_of_same_members
  intro a
  constructor
  · intro au
    obtain ⟨aδ,f,fi,fa,cone⟩ := (ur a).mp au
    obtain ⟨b,bδ,fb⟩ := large.fn.2.2 f (isub f fi)
    have eq := rank f a b fa fb
    exact (ur' a).mpr ⟨dsub a aδ,f,isub f fi,eq.symm ▸ fb,cone⟩
  · intro au
    obtain ⟨aδ,f,fi,fa,c,cr,cone⟩ := (ur' a).mp au
    obtain ⟨o,og⟩ := og
    have ff := (large.space f).mp ((large.inv f).mp fi).1
    obtain ⟨g,gf,gi,tr⟩ := vp_invariant_truncate Z ff ((large.inv f).mp fi).2 og
    have gI := (small.inv g).mpr ⟨(small.space g).mpr gf,gi⟩
    have eqcone : VpInvEq (M:=M) R S f g := by
      refine ⟨c,cr,?_⟩
      intro x xr cx
      obtain ⟨v,vS,xv⟩ := cone x xr cx
      exact ⟨v,v,xv,tr x v xv (sγ v vS),fun _=>Iff.rfl⟩
    obtain ⟨b,bδ,gb⟩ := small.fn.2.2 g gI
    obtain ⟨b',b'δ,gb'⟩ := large.fn.2.2 g (isub g gI)
    have eq := (large.read f g a b' fa gb').1.mpr eqcone
    have eq' := rank g b b' gb gb'
    have gg : VpOnCone (M:=M) R S g S :=
      ⟨c,cr,fun x xr cx=>by
        obtain ⟨v,vS,xv⟩ := cone x xr cx
        exact ⟨v,vS,tr x v xv (sγ v vS)⟩⟩
    exact (eq.trans eq'.symm).symm ▸ (ur b).mpr ⟨bδ,g,gI,gb,gg⟩

set_predicate VpConstant / vpConstant_m (R f a) in M :=
  ⟪∀ x ∈ R,rd_entry0_sat_l(x,a,f)⟫

/-- Every ordinal below the chosen alphabet has its constant section
in the invariant table. The constant ranks are strictly increasing. -/
theorem vp_rank_constant {R S γ F I δ k a : M.Domain}
    (t : VpRankTable Z R S γ F I δ k) (ag : M.mem a γ) :
    ∃ f b,M.mem f I ∧ M.mem b δ ∧ Rd_entry_d f b k ∧ VpConstant (M:=M) R f a := by
  obtain ⟨f,ff,fr⟩ := fn0_constant_l K (A:=R) ag
  have fi : VpInvariant (M:=M) S f := by
    intro x y i j xi yj _
    have eqi := ((fr x i).mp xi).2
    have eqj := ((fr y j).mp yj).2
    exact eqi.trans eqj.symm ▸ fun _=>Iff.rfl
  have fI := (t.inv f).mpr ⟨(t.space f).mpr (fn0_function_l K ff),fi⟩
  obtain ⟨b,bδ,fb⟩ := t.fn.2.2 f fI
  exact ⟨f,b,fI,bδ,fb,fun x xr=>(fr x a).mpr ⟨xr,rfl⟩⟩

/-- The true ordinal rank alphabet contains the original ordinal.
This gives representatives for any prescribed ordinal by taking the
original alphabet larger than it. -/
theorem vp_rank_base_covered {w R S γ F I δ k : M.Domain}
    (real : Baire_d J w R) (ord : M.IsOrdinal γ)
    (t : VpRankTable Z R S γ F I δ k) : M.MemberSubset γ δ := by
  obtain ⟨z,_,zw⟩ := real.1.1.1
  obtain ⟨c,cf,_⟩ := fn0_constant_l K (A:=w) zw
  have cr := (real.2 c).mpr (fn0_function_l K cf)
  have compare {a b f g u v : M.Domain}
      (fa : VpConstant (M:=M) R f a) (gb : VpConstant (M:=M) R g b)
      (fu : Rd_entry_d f u k) (gv : Rd_entry_d g v k)
      (ab : M.mem a b) : M.mem u v :=
    (t.read f g u v fu gv).2.mpr ⟨c,cr,fun x xr _=>⟨a,b,fa x xr,gb x xr,ab⟩⟩
  obtainₛ Bad,br := ⟪a ∈ γ | ∃ f b,rd_entry0_sat_l(f,b,k) ∧ VpConstant(R,f,a) ∧ ¬ (a ⊆ b)⟫
  have no : ∀ a,¬ M.mem a Bad := by
    intro a ab
    obtain ⟨a,ab,min⟩ := KP.mem_minimal_exists_d K ⟨a,ab⟩
    obtain ⟨ag,f,b,fb,fa,notSub⟩ := (br a).mp ab
    apply notSub
    intro u ua
    have ug := ord.transitive a ag u ua
    obtain ⟨g,v,gi,vδ,gv,gu⟩ := vp_rank_constant Z t ug
    have vb := compare gu fa gv fb ua
    have uv : M.MemberSubset u v := Classical.byContradiction fun no=>
      min u ((br u).mpr ⟨ug,g,v,gv,gu,no⟩) ua
    have uo := ord.mem ug
    have vo := t.ordinal.mem vδ
    rcases KP.ordinal_trichotomy_l K uo vo with eq|lt|gt
    · exact eq.symm ▸ vb
    · exact (t.ordinal.mem (t.fn.output_mem_of_pairMember fb)).transitive v vb u lt
    · exact (KP.mem_irrefl_d K v (uv v gt)).elim
  intro a ag
  obtain ⟨f,b,fi,bδ,fb,fa⟩ := vp_rank_constant Z t ag
  have ab : M.MemberSubset a b := Classical.byContradiction fun h=>no a ((br a).mpr ⟨ag,f,b,fb,fa,h⟩)
  rcases KP.ordinal_trichotomy_l K (ord.mem ag) (t.ordinal.mem bδ) with eq|lt|gt
  · exact eq.symm ▸ bδ
  · exact t.ordinal.transitive b bδ a lt
  · exact (KP.mem_irrefl_d K b (ab b gt)).elim

#print axioms vp_code_image_stable
#print axioms vp_rank_base_covered
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
