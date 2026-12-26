import ColumnReadyConeRep
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1600000

theorem vp_raw_cone_rep {R S A B L o p g c : M.Domain}
    (cr : M.mem c R) (gf : M.IsSetFunction I g)
    (le : ∀x y,M.mem x R→M.mem y R→(Rd_entry_d x y A↔RelLe S x y))
    (read : ∀x,M.mem x R→Rd_entry_d c x A→∀d,RelDegree R S x d→
      ∃v,M.mem v B∧VpConeRaw L p x v∧Rd_entry_d d v g)
    (unique : ∀x v t,M.mem x R→M.mem v B→M.mem t B→VpConeRaw L p x v→VpConeRaw L p x t→v=t) :
    VpConeRep R S A B L o p g := by
  have valid := vp_raw_code_valid Z cr gf le read unique
  refine ⟨c,cr,?_⟩
  intro x xr cx d dx
  obtain ⟨v,vb,raw,dv⟩ := read x xr cx d dx
  exact ⟨v,vb,⟨vb,.inl ⟨valid,raw⟩⟩,dv⟩

theorem vp_cone_compare_exact {w R S A B L o D U p q g h : M.Domain}
    (real : Baire_d I w R) (space : RelDegreeSpace R S D) (law : RelMartin R S D U)
    (le : ∀x y,M.mem x R→M.mem y R→(Rd_entry_d x y A↔RelLe S x y))
    (unique : ∀p x v t,M.mem p R→M.mem x R→M.mem v B→M.mem t B→
      VpConeRaw L p x v→VpConeRaw L p x t→v=t)
    (pr : M.mem p R) (qr : M.mem q R) (gf : M.IsSetFunction I g) (hf : M.IsSetFunction I h)
    (rep : VpConeRep R S A B L o p g) (rep' : VpConeRep R S A B L o q h) :
    VpConeCompare R A B L o p q↔RelLt U g h := by
  obtain ⟨c,cr,read⟩ := rep
  obtain ⟨c',cr',read'⟩ := rep'
  obtain ⟨d,dr,cd,c'd⟩ := rel_le_canonical_pair Z (S:=S) real cr cr'
  constructor
  · rintro ⟨b,br,compare⟩
    obtain ⟨k,kr,dk,bk⟩ := rel_le_canonical_pair Z (S:=S) real dr br
    obtainₛ X,cut := ⟪f∈D | ∃v t,rd_entry0_sat_l(f,v,g)∧rd_entry0_sat_l(f,t,h)∧v∈t⟫
    have cxLaw : RelCone R S k X := by
      intro x xr f kx deg
      have cx := (le c x cr xr).mpr (rel_le_trans Z cd (rel_le_trans Z dk kx))
      have c'x := (le c' x cr' xr).mpr (rel_le_trans Z c'd (rel_le_trans Z dk kx))
      have bx := (le b x br xr).mpr (rel_le_trans Z bk kx)
      obtain ⟨v,vb,t,tb,pv,qt,vt⟩ := compare x xr bx
      obtain ⟨r,rb,px,fr⟩ := read x xr cx f deg
      obtain ⟨s,sb,qx,fs⟩ := read' x xr c'x f deg
      obtain rfl := vp_cone_value_unique (unique p x · · pr xr) pv px
      obtain rfl := vp_cone_value_unique (unique q x · · qr xr) qt qx
      exact (cut f).mpr ⟨(space f).mpr ⟨x,xr,deg⟩,v,t,fr,fs,vt⟩
    have xu : M.mem X U := (law X).mpr ⟨fun f fx=>((cut f).mp fx).1,k,kr,cxLaw⟩
    exact ⟨X,xu,fun f fx=>((cut f).mp fx).2⟩
  · rintro ⟨X,xu,compare⟩
    obtain ⟨_,b,br,cone⟩ := (law X).mp xu
    obtain ⟨k,kr,dk,bk⟩ := rel_le_canonical_pair Z (S:=S) real dr br
    refine ⟨k,kr,?_⟩
    intro x xr kx'
    have kx := (le k x kr xr).mp kx'
    obtain ⟨f,deg⟩ := relative_degree Z R S x
    obtain ⟨v,t,fv,ft,vt⟩ := compare f (cone x xr f (rel_le_trans Z bk kx) deg)
    have cx := (le c x cr xr).mpr (rel_le_trans Z cd (rel_le_trans Z dk kx))
    have c'x := (le c' x cr' xr).mpr (rel_le_trans Z c'd (rel_le_trans Z dk kx))
    obtain ⟨r,rb,px,fr⟩ := read x xr cx f deg
    obtain ⟨s,sb,qx,fs⟩ := read' x xr c'x f deg
    obtain rfl := gf.2 _ _ _ fv fr
    obtain rfl := hf.2 _ _ _ ft fs
    exact ⟨v,rb,t,sb,px,qx,vt⟩

/-- The cone comparison is the genuine quotient norm, not just
a relation on eventually compatible partial diagrams. Every code
has an actual section, every section has a code modulo the cone,
and ranking of sections is the true quotient rank. -/
theorem vp_cone_norm_exists {w R S A B L o D U F X δ Kmap : M.Domain}
    (real : Baire_d I w R) (space : RelDegreeSpace R S D) (law : RelMartin R S D U)
    (le : ∀x y,M.mem x R→M.mem y R→(Rd_entry_d x y A↔RelLe S x y))
    (secs : RelSectionSet D F B X) (ob : M.mem o B)
    (zero : ∀d a,Rd_entry_d d a F→M.mem o a)
    (typed : ∀p x d v a,M.mem p R→M.mem x R→M.mem v B→RelDegree R S x d→VpConeRaw L p x v→
      Rd_entry_d d a F→M.mem v a)
    (unique : ∀p x v t,M.mem p R→M.mem x R→M.mem v B→M.mem t B→
      VpConeRaw L p x v→VpConeRaw L p x t→v=t)
    (cover : ∀g,M.mem g X→∃p,M.mem p R∧VpConeRep R S A B L o p g)
    (ord : M.IsOrdinal δ)
    (kf : M.IsSetFunctionFromTo I Kmap X δ) (ko : M.IsSetSurjectiveOnto I Kmap X δ)
    (rank : ∀g h i j,Rd_entry_d g i Kmap→Rd_entry_d h j Kmap→(RelLt U g h↔M.mem i j)) :
    ∃N,M.IsSetFunctionFromTo I N R δ∧M.IsSetSurjectiveOnto I N R δ∧
      ∀p q i j,Rd_entry_d p i N→Rd_entry_d q j N→(VpConeCompare R A B L o p q↔M.mem i j) := by
  have reps p (pr : M.mem p R) := vp_cone_rep_exists Z real space le secs pr ob zero
    (fun x d v a xr vb deg raw da=>typed p x d v a pr xr vb deg raw da)
  have comp p q g h i j (pr : M.mem p R) (qr : M.mem q R)
      (gx : M.mem g X) (hx : M.mem h X) (gi : Rd_entry_d g i Kmap) (hj : Rd_entry_d h j Kmap)
      (rep : VpConeRep R S A B L o p g) (rep' : VpConeRep R S A B L o q h) :
      VpConeCompare R A B L o p q↔M.mem i j :=
    (vp_cone_compare_exact Z real space law le unique pr qr
      (fn0_function_l K ((secs g).mp gx).1).1 (fn0_function_l K ((secs h).mp hx).1).1 rep rep').trans (rank g h i j gi hj)
  have uniq p g h i j (pr : M.mem p R)
      (gx : M.mem g X) (hx : M.mem h X) (gi : Rd_entry_d g i Kmap) (hj : Rd_entry_d h j Kmap)
      (rep : VpConeRep R S A B L o p g) (rep' : VpConeRep R S A B L o p h) : i=j := by
    have no : ¬ VpConeCompare R A B L o p p :=
      fun yes=>KP.mem_irrefl_d K i ((comp p p g g i i pr pr gx gx gi gi rep rep).mp yes)
    have oi := ord.mem (kf.output_mem_of_pairMember gi)
    have oj := ord.mem (kf.output_mem_of_pairMember hj)
    rcases KP.ordinal_trichotomy_l K oi oj with eq|ij|ji
    · exact eq
    · exact (no ((comp p p g h i j pr pr gx hx gi hj rep rep').mpr ij)).elim
    · exact (no ((comp p p h g j i pr pr hx gx hj gi rep' rep).mpr ji)).elim
  obtainₛ (point) N,nf,read := ⟪p∈R ↦ i∈δ | ∃g∈X,VpConeRep(R,S,A,B,L,o,p,g)∧rd_entry0_sat_l(g,i,Kmap)⟫ using I
  case value =>
    intro p pr
    obtain ⟨g,gx,rep⟩ := reps p pr
    obtain ⟨i,id,gi⟩ := kf.2.2 g gx
    exact ⟨i,id,⟨g,gx,rep,gi⟩,fun j ⟨h,hx,rep',hj⟩=>uniq p g h i j pr gx hx gi hj rep rep'⟩
  have no : M.IsSetSurjectiveOnto I N R δ := fun i id=>by
    obtain ⟨g,gx,gi⟩ := ko i id
    obtain ⟨p,pr,rep⟩ := cover g gx
    exact ⟨p,pr,(read p i).mpr ⟨pr,g,gx,rep,gi⟩⟩
  refine ⟨N,nf,no,?_⟩
  intro p q i j pi qj
  obtain ⟨pr,g,gx,rep,gi⟩ := (read p i).mp pi
  obtain ⟨qr,h,hx,rep',hj⟩ := (read q j).mp qj
  exact comp p q g h i j pr qr gx hx gi hj rep rep'

#print axioms vp_raw_cone_rep
#print axioms vp_cone_compare_exact
#print axioms vp_cone_norm_exists
end UltimateL.RouteCol

