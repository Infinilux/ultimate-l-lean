import UBRelativeSectionReader
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 1900000

/-- The response value from a fixed strategy is an actual value
of its original coded section, without use of the quotient. -/
theorem section_reader_response_hit {w R S E L H n c σ g d v T idx : M.Domain}
    (num : Gs_number_d J w T idx) (dec : Gs_decode_d J w T idx c σ)
    (enum : M.IsSetFunction J E)
    (enum_fn : ∀ x e,Rd_entry_d x e E → M.IsSetFunction J e)
    (gcode : RelSectionCode Z w R S E L H idx n c g)
    (resp : RelResponseValue Z w R S E L H σ n d v) :
    Rd_entry_d d v g := by
  obtain ⟨τ,eq,gw₀⟩ := gcode
  have eqτ : τ=σ := re_unique_l J Z.1 eq (gs_decode_re Z num dec)
  obtain ⟨r,rr,follow,x,xr,y,yr,l,yh,xy,yd,e,ye,nv⟩ := resp
  obtain ⟨a,ar,b,br,al,bh,ab,q,u,e',bq,qu,be,nu⟩ := gw₀ r rr (eqτ.symm ▸ follow)
  have eax := re_unique_l J Z.1 al l
  have eby := re_unique_l J Z.1 bh yh
  subst a
  subst b
  have ed : q=d := (relative_degree_eq Z br yr bq yd).mpr ⟨rel_le_refl Z S y,rel_le_refl Z S y⟩
  subst q
  have ee : e'=e := enum.2 _ _ _ be ye
  subst e'
  have uv : u=v := (enum_fn y e ye).2 _ _ _ nu nv
  exact uv ▸ qu

/-- A winning response strategy really recovers the original degree
section modulo the Martin measure. Its canonical reader refers only
to old E and the real play/strategy (not to the given section). -/
theorem section_reader_mod {w R S D U E T idx L H n c σ g h F V z B : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J)
    (space : RelDegreeSpace R S D) (law : RelMartin R S D U)
    (words : Fseq_space_d J w w T) (num : Gs_number_d J w T idx) (clock : Turns Z w L H)
    (uniform : ∀ y A (seed : Seed (M:=M) S y A),
      let W := la_model_zf_l A Z seed.transitive
      ∃ v l h : (relativeModel Z A).Domain,
        v.val=w ∧ l.val=L ∧ h.val=H ∧ Turns W v l h)
    (cr : M.mem c R) (dec : Gs_decode_d J w T idx c σ)
    (enum : M.IsSetFunction J E)
    (enum_fn : ∀ x e,Rd_entry_d x e E → M.IsSetFunction J e)
    (ff : M.IsSetFunctionFromTo J F D B)
    (gsec : RelSection D F V g)
    (cover : ∀ d a v,Rd_entry_d d a F→M.mem v a→M.mem v V)
    (gcode : RelSectionCode Z w R S E L H idx n c g)
    (read : RelCanonicalRead Z w R S E L H σ n F D V z h) :
    RelEq U g h := by
  have gf := fn0_function_l K gsec.1
  have hit (d v : M.Domain) (resp : RelResponseValue Z w R S E L H σ n d v) : Rd_entry_d d v g :=
    section_reader_response_hit Z num dec enum enum_fn gcode resp
  obtain ⟨τ,eq,gw₀⟩ := gcode
  have eqτ : τ=σ := re_unique_l J Z.1 eq (gs_decode_re Z num dec)
  have read_hit d v (dd : M.mem d D) (resp : RelResponseValue Z w R S E L H σ n d v) : Rd_entry_d d v h := by
    obtain ⟨a,_,da⟩ := ff.2.2 d dd
    have dv := hit d v resp
    have va := gsec.2 d a v da dv
    exact (read.2 d dd a da v).mpr (.inl ⟨cover d a v da va,va,resp,
      fun b _ _ rb=>gf.1.2 _ _ _ (hit d b rb) dv⟩)
  obtainₛ A,ar := ⟪d∈D | ∃ v,rd_entry0_sat_l(d,v,g) ∧ rd_entry0_sat_l(d,v,h)⟫
  obtainₛ C,cl := ⟪d∈D | d ∉ A⟫
  obtainₛ P,pow := ⟪𝒫(D)⟫
  have ultra := relative_martin_maximal Z real ad space law
  rcases maximal_decides_d K pow ultra (fun d da=>((ar d).mp da).1) cl with large|large
  · exact ⟨A,large,fun d da=>((ar d).mp da).2⟩
  · obtain ⟨_,b,br,cone⟩ := (law C).mp large
    obtain ⟨p,pr,cp,bp⟩ := rel_le_canonical_pair Z (S:=S) real cr br
    obtain ⟨r,rr,_,follow,left⟩ := relative_play_split Z real words num cr pr dec cp clock uniform false
    obtain ⟨x,xr,y,yr,l,yh,xy,d,v,e,yd,dv,ye,nv⟩ := gw₀ r rr (eqτ.symm ▸ follow)
    have ex : x=p := re_unique_l J Z.1 l left
    subst x
    have dd := (space d).mpr ⟨y,yr,yd⟩
    have resp : RelResponseValue Z w R S E L H σ n d v :=
      ⟨r,rr,follow,p,pr,y,yr,left,yh,xy,yd,e,ye,nv⟩
    exact (((cl d).mp (cone y yr d (rel_le_trans Z bp xy) yd)).2
      ((ar d).mpr ⟨dd,v,dv,read_hit d v dd resp⟩)).elim

#print axioms section_reader_response_hit
#print axioms section_reader_mod
end UltimateL.HODSeat.RelativeDegree
