import UBRelativeEnumeration
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

set_predicate RelDigit / relDigit_m (R S E g x n) in M :=
  ⟪∃ d v e,RelDegree(R,S,x,d) ∧ rd_entry0_sat_l(d,v,g) ∧
    rd_entry0_sat_l(x,e,E) ∧ rd_entry0_sat_l(n,v,e)⟫
set_predicate RelEq / relEq_m (U g h) in M :=
  ⟪∃ A ∈ U, ∀ d ∈ A, ∃ v,rd_entry0_sat_l(d,v,g) ∧ rd_entry0_sat_l(d,v,h)⟫

/-- Countable completeness is applied to a true relation of *degrees*
and digits, which may use different x representatives for the same
degree. No assumption of invariance of the chosen local enumeration. -/
theorem section_positive_digit {w R S T D U F G E Y g V : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J)
    (space : RelDegreeSpace R S D) (law : RelMartin R S D U)
    (cc : FilterZF.Cc_d w D U)
    (sub : M.MemberSubset G R) (positive : RelPositive R S G)
    (enum : M.IsSetFunctionFromTo J E G Y)
    (good : ∀ x e,Rd_entry_d x e E → RelEnumWitness Z w R S T F x e)
    (ff : M.IsSetFunction J F) (gf : M.IsSetFunctionFromTo J g D V)
    (sectionLaw : ∀ d v a,Rd_entry_d d v g → Rd_entry_d d a F → M.mem v a) :
    ∃ n,M.mem n w ∧ ∃ B,RelPositive R S B ∧
      ∀ x,M.mem x B ↔ M.mem x R ∧ RelDigit R S E g x n := by
  -- Keep the existing public parameter for compatibility.
  have _ := ff
  have ultra := relative_martin_maximal Z real ad space law
  obtainₛ A,sa := ⟪d ∈ D | ∃ x ∈ G,RelDegree(R,S,x,d)⟫
  obtainₛ C,sc := ⟪d ∈ D | d ∉ A⟫
  obtainₛ P,pow := ⟪𝒫(D)⟫
  have au : M.mem A U := by
    rcases maximal_decides_d K pow ultra (fun d da => ((sa d).mp da).1) sc with h|h
    · exact h
    · obtain ⟨_,c,cr,cone⟩ := (law C).mp h
      obtain ⟨x,xr,xG,cx⟩ := positive c cr
      obtain ⟨d,degree⟩ := relative_degree Z R S x
      exact (((sc d).mp (cone x xr d cx degree)).2
        ((sa d).mpr ⟨(space d).mpr ⟨x,xr,degree⟩,x,xG,degree⟩)).elim
  obtainₛ W,un := ⟪D ∪ w⟫
  obtainₛ P',_rel,rp := ⟪d,n ∈ W | ∃ x ∈ R, RelDegree(R,S,x,d) ∧ RelDigit(R,S,E,g,x,n)⟫ using J
  have cover d (da : M.mem d A) : ∃ n,M.mem n w ∧ Rd_entry_d d n P' := by
    obtain ⟨dd,x,xG,degree⟩ := (sa d).mp da
    obtain ⟨e,_,xe⟩ := enum.2.2 x xG
    obtain ⟨_,d',a,dg,da',ef,onto⟩ := good x e xe
    have xr := sub x xG
    have eqd : d'=d := (relative_degree_eq Z xr xr dg degree).mpr ⟨rel_le_refl Z S x,rel_le_refl Z S x⟩
    subst d'
    obtain ⟨v,_,dv⟩ := gf.2.2 d dd
    obtain ⟨n,nw,nv⟩ := onto v (sectionLaw d v a dv da')
    exact ⟨n,nw,(rp d n).mpr ⟨(un d).mpr (.inl dd),(un n).mpr (.inr nw),
      x,xr,degree,d,v,e,degree,dv,xe,nv⟩⟩
  obtain ⟨n,nw,B,bu,hit⟩ := gh_stable_digit Z ultra cc au cover
  obtainₛ B',sb := ⟪x ∈ R | RelDigit(R,S,E,g,x,n)⟫
  refine ⟨n,nw,B',?_,sb⟩
  intro c cr
  obtain ⟨_,b,br,cone⟩ := (law B).mp bu
  obtain ⟨p,pr,cp,bp⟩ := rel_le_canonical_pair Z (S:=S) real cr br
  obtain ⟨d,degree⟩ := relative_degree Z R S p
  obtain ⟨_,_,x,xr,xd,xn⟩ := (rp d n).mp (hit d (cone p pr d bp degree))
  have px := ((relative_degree_eq Z pr xr degree xd).mp rfl).1
  exact ⟨x,xr,(sb x).mpr ⟨xr,xn⟩,rel_le_trans Z cp px⟩

set_predicate RelSectionCode / relSectionCode_m (w R S E L H idx n c g) in M using J,Z.1 :=
  ⟪∃ σ, re_sat_l(idx,c,σ) ∧ ∀ r ∈ R, Gm_follows_d[false] (w,σ,r) →
      ∃ x ∈ R, ∃ y ∈ R, re_sat_l(L,r,x) ∧ re_sat_l(H,r,y) ∧ RelLe(S,x,y) ∧ RelDigit(R,S,E,g,y,n)⟫

theorem gs_decode_re {w T idx c σ : M.Domain}
    (num : Gs_number_d J w T idx) (decode : Gs_decode_d J w T idx c σ) :
    Re_d J idx c σ := by
  refine ⟨decode.1.1.1,fun s v => ?_⟩
  constructor
  · intro sv
    exact (decode.2 s v (decode.1.input_mem_of_pairMember sv)).mpr sv
  · rintro ⟨i,si,iv⟩
    exact (decode.2 s v (num.function.1.input_mem_of_pairMember si)).mp ⟨i,si,iv⟩

theorem section_code_exists {w R S D U F G E Y g V T idx L H P : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J)
    (space : RelDegreeSpace R S D) (law : RelMartin R S D U)
    (cc : FilterZF.Cc_d w D U) (sub : M.MemberSubset G R) (positive : RelPositive R S G)
    (enum : M.IsSetFunctionFromTo J E G Y)
    (good : ∀ x e,Rd_entry_d x e E → RelEnumWitness Z w R S P F x e)
    (ff : M.IsSetFunction J F) (gf : M.IsSetFunctionFromTo J g D V)
    (sectionLaw : ∀ d v a,Rd_entry_d d v g → Rd_entry_d d a F → M.mem v a)
    (words : Fseq_space_d J w w T) (num : Gs_number_d J w T idx) (clock : Turns Z w L H)
    (uniform : ∀ y A (seed : Seed (M:=M) S y A),
      let W := la_model_zf_l A Z seed.transitive
      ∃ v l h : (relativeModel Z A).Domain,
        v.val=w ∧ l.val=L ∧ h.val=H ∧ Turns W v l h) :
    ∃ n c,M.mem n w ∧ M.mem c R ∧ RelSectionCode Z w R S E L H idx n c g := by
  obtain ⟨n,nw,B,pos,spec⟩ := section_positive_digit Z real ad space law cc sub positive enum good ff gf sectionLaw
  obtain ⟨c,σ,cr,dec,win⟩ := positive_response_game Z real ad words num clock uniform pos
  refine ⟨n,c,nw,cr,σ,gs_decode_re Z num dec,?_⟩
  intro r rr follow
  obtain ⟨x,xr,y,yr,yB,l,h,xy⟩ := win r rr follow
  exact ⟨x,xr,y,yr,l,h,xy,((spec y).mp yB).2⟩

/-- The same (n, strategy-code) describes at most one degree class.
Cofinal responses suffice because equality of actual sections is
intrinsically degree-invariant. -/
theorem section_code_unique_mod {w R S D U E T idx L H n c g h : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J)
    (space : RelDegreeSpace R S D) (law : RelMartin R S D U)
    (words : Fseq_space_d J w w T) (num : Gs_number_d J w T idx) (clock : Turns Z w L H)
    (uniform : ∀ y A (seed : Seed (M:=M) S y A),
      let W := la_model_zf_l A Z seed.transitive
      ∃ v l h : (relativeModel Z A).Domain,
        v.val=w ∧ l.val=L ∧ h.val=H ∧ Turns W v l h)
    (cr : M.mem c R) (enum : M.IsSetFunction J E)
    (gcode : RelSectionCode Z w R S E L H idx n c g)
    (hcode : RelSectionCode Z w R S E L H idx n c h)
    (gfn : M.IsSetFunction J g) (hfn : M.IsSetFunction J h)
    (enum_fn : ∀ x e,Rd_entry_d x e E → M.IsSetFunction J e) :
    RelEq U g h := by
  -- Keep the existing public parameter for compatibility.
  have _ := gfn
  have _ := hfn
  obtain ⟨σ,dec⟩ := gs_decode_l J Z num.function.1 ((real.2 c).mp cr)
  obtain ⟨σ',eq,gw⟩ := gcode
  obtain rfl := re_unique_l J Z.1 eq (gs_decode_re Z num dec)
  obtain ⟨τ,eq,hw⟩ := hcode
  obtain rfl := re_unique_l J Z.1 eq (gs_decode_re Z num dec)
  obtainₛ A,sa := ⟪d ∈ D | ∃ v,rd_entry0_sat_l(d,v,g) ∧ rd_entry0_sat_l(d,v,h)⟫
  obtainₛ C,sc := ⟪d ∈ D | d ∉ A⟫
  obtainₛ P,pow := ⟪𝒫(D)⟫
  have ultra := relative_martin_maximal Z real ad space law
  rcases maximal_decides_d K pow ultra (fun d da => ((sa d).mp da).1) sc with au|cu
  · exact ⟨A,au,fun d da => ((sa d).mp da).2⟩
  · obtain ⟨_,b,br,cone⟩ := (law C).mp cu
    obtain ⟨p,pr,cp,bp⟩ := rel_le_canonical_pair Z (S:=S) real cr br
    obtain ⟨r,rr,_,follow,left⟩ := relative_play_split Z real words num cr pr dec cp clock uniform false
    obtain ⟨x,xr,y,yr,l,r',xy,d,v,e,yd,dv,ye,nv⟩ := gw r rr follow
    obtain ⟨x',_,y',yr',l',r'',xy',d',v',e',yd',dv',ye',nv'⟩ := hw r rr follow
    have eqx : x=p := re_unique_l J Z.1 l left
    subst x
    have eqy : y'=y := re_unique_l J Z.1 r'' r'
    subst y'
    have eqd : d'=d := (relative_degree_eq Z yr yr yd' yd).mpr ⟨rel_le_refl Z S y,rel_le_refl Z S y⟩
    subst d'
    have eqe : e'=e := enum.2 _ _ _ ye' ye
    subst e'
    have eqv : v'=v := (enum_fn y e ye).2 n v' v nv' nv
    subst v'
    exact (((sc d).mp (cone y yr d (rel_le_trans Z bp xy) yd)).2
      ((sa d).mpr ⟨(space d).mpr ⟨y,yr,yd⟩,v,dv,dv'⟩)).elim

#print axioms section_positive_digit
#print axioms section_code_exists
#print axioms section_code_unique_mod
end UltimateL.HODSeat.RelativeDegree
