import ColumnMaximalDigitRead
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka.Strong UltimateL.Intro.Wadge
open UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2100000

/-- For a maximal ordinal seed, each already-existing real function
is closed on an actual cone of its relative real degrees. This uses a
digit trace, not a uniformization principle or representative choice. -/
theorem vp_maximal_real_function_closure {w R o S F : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I) (dc : Dc_d I w)
    (oe : ∀a,¬M.mem a o) (ow : M.mem o w)
    (sord : ∀q,M.mem q S→M.IsOrdinal q)
    (inf : LocalInfinityClause Z R)
    (max : ∀P,(∀q,M.mem q P→M.IsOrdinal q)→
      ∃c,M.mem c R∧∀y,M.mem y R→RelLe (M:=M) o c y→RelativeIncl (M:=M) R P S y)
    (ff : M.IsSetFunctionFromTo I F R R) :
    ∃c,M.mem c R∧∀y d,M.mem y R→RelLe S c y→RelDegree R S y d→
      ∀x b,M.mem x d→Rd_entry_d x b F→M.mem b d := by
  obtain ⟨L,H,clock,uniform⟩ := relative_clock Z (S:=S) real.1
  obtainₛ A,ar := ⟪r∈R | ∃x∈R,∃n∈w,∃m∈w,VpRealDigitCode(R,L,H,o,x,n,m,r)∧
    ∃b,rd_entry0_sat_l(x,b,F)∧rd_entry0_sat_l(n,m,b)⟫ using I
  have spec r (rr : M.mem r R) x n m (xr : M.mem x R) (nw : M.mem n w) (mw : M.mem m w)
      (code : VpRealDigitCode Z R L H o x n m r) :
      M.mem r A↔∃b,Rd_entry_d x b F∧Rd_entry_d n m b := by
    constructor
    · intro ra
      obtain ⟨_,x',_,n',_,m',_,code',b,xb,nm⟩ := (ar r).mp ra
      obtain ⟨rfl,rfl,rfl⟩ := vp_real_digit_code_unique Z real code code'
      exact ⟨b,xb,nm⟩
    · intro h
      exact (ar r).mpr ⟨rr,x,xr,n,nw,m,mw,code,h⟩
  obtain ⟨c,cr,cap⟩ := vp_maximal_computes_all_traces Z real ad dc sord inf max A
    (fun r ra=>((ar r).mp ra).1)
  refine ⟨c,cr,?_⟩
  intro y d yr cy degree x b xd xb
  obtain ⟨T,seed⟩ := seed_exists Z S y
  obtain ⟨U,factor⟩ := seed_exists Z S d
  obtainₛ B,law := ⟪r∈A | r∈d⟫
  have BT := (relative_degree_factor Z real yr seed degree factor B).mpr
    (cap y d U B yr cy degree factor law)
  let N := relativeModel Z T
  let W := la_model_zf_l T Z seed.transitive
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  obtain ⟨v,r,ve,re,inner⟩ := relative_degree_is_inner_reals Z real seed degree
  obtain ⟨v',l,h,v'e,le,he,turn⟩ := uniform y T seed
  have vv : v'=v := e.inj (v'e.trans ve.symm)
  subst v'
  obtain ⟨z,ze,zw⟩ := inner.1.1.1
  have zo : e.map z=o := Z.1.eq_of_same_members _ _ (fun a=>⟨fun az=>by
    obtain ⟨k,kz,_⟩ := (e.full z a).mp az
    exact (ze k kz).elim,fun ao=>(oe a ao).elim⟩)
  have sub : M.MemberSubset (e.map r) R := fun a ar=>((degree a).mp (re ▸ ar)).1
  let a : N.Domain := ⟨B,BT⟩
  let x' : N.Domain := ⟨x,(rel_le_seed Z seed).mp ((degree x).mp xd).2⟩
  have xr : N.mem x' r := e.mem.mp (show M.mem x r.val from re.symm ▸ xd)
  have trace z₀ : M.mem z₀ (e.map a)↔M.mem z₀ A∧M.mem z₀ (e.map r) :=
    (law z₀).trans (and_congr_right (fun _=>re.symm ▸ Iff.rfl))
  obtain ⟨b',xb'⟩ := vp_trace_recover_value Z W e real ff inner turn ve le he zo ow sub trace spec xr
  have be : e.map b'=b := ff.1.2 x _ _ xb' xb
  exact (degree b).mpr ⟨ff.output_mem_of_pairMember xb,(rel_le_seed Z seed).mpr (be ▸ b'.property)⟩

#print axioms vp_maximal_real_function_closure
end UltimateL.RouteCol
