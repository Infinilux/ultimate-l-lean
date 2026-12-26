import ColumnZhuGoodOrderProperties
import ColumnZhuBadFrameImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {N M:Structure.{0}}(W:N.Models ZF)(Z:M.Models ZF)(e:FullMap N M)
local_alias "K" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "K'" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K'
set_option maxHeartbeats 6000000

include W Z in
theorem zhu_product_pull {A B P:N.Domain}(p:M.IsCartesianProduct J (e.map P) (e.map A) (e.map B)):
    N.IsCartesianProduct I P A B:=by
  intro t
  constructor
  · intro tp
    obtain ⟨a,aa,b,bb,p⟩:=(p (e.map t)).mp (e.mem.mpr tp)
    obtain ⟨a₀,aa₀,rfl⟩:=(e.full A a).mp aa
    obtain ⟨b₀,bb₀,rfl⟩:=(e.full B b).mp bb
    exact ⟨a₀,aa₀,b₀,bb₀,(image_kpair_iff_l K Z.1 e.map e.inj e.full).mpr p⟩
  · rintro ⟨a,aa,b,bb,tab⟩
    exact e.mem.mp ((p (e.map t)).mpr ⟨e.map a,e.mem.mpr aa,e.map b,e.mem.mpr bb,image_kpair_l e.map e.full tab⟩)

include Z in
theorem zhu_frame_maps_unique {w Λ P Q C cr cd cr' cd':M.Domain}
    (f:ZhuGlobalCertFrame Z w Λ P Q C cr cd)(g:ZhuGlobalCertFrame Z w Λ P Q C cr' cd'):
    cr=cr'∧cd=cd':=by
  have same {A B:M.Domain}(af:M.IsSetFunction J A)(bf:M.IsSetFunction J B)
      (eq:∀i v,Rd_entry_d i v A↔Rd_entry_d i v B): A=B:=by
    apply Z.1.eq_of_same_members
    intro p
    constructor
    · intro pa
      obtain ⟨i,v,pp⟩:=af.1 p pa
      obtain ⟨q,qp,qb⟩:=(eq i v).mp ⟨p,pp,pa⟩
      exact J.unique qp pp▸qb
    · intro pb
      obtain ⟨i,v,pp⟩:=bf.1 p pb
      obtain ⟨q,qp,qa⟩:=(eq i v).mpr ⟨p,pp,pb⟩
      exact J.unique qp pp▸qa
  exact ⟨same f.rFn.1 g.rFn.1 (fun i v=>(f.rRead i v).trans (g.rRead i v).symm),
    same f.dFn.1 g.dFn.1 (fun i v=>(f.dRead i v).trans (g.dRead i v).symm)⟩

include W Z in
theorem zhu_lower_cert_frame {w Λ P Q C F T:N.Domain}{cr cd:M.Domain}
    (hw:N.IsOmega w)(frame:ZhuGlobalCertFrame Z (e.map w) (e.map Λ) (e.map P) (e.map Q) (e.map C) cr cd)
    (words:Fseq_space_d J (e.map w) (e.map C) (e.map F))(tree:Tree_d (e.map F) (e.map T)):
    ∃cr₀ cd₀,e.map cr₀=cr∧e.map cd₀=cd∧ZhuGlobalCertFrame W w Λ P Q C cr₀ cd₀∧Fseq_space_d I w C F∧Tree_d F T:=by
  have pp:=zhu_product_pull W Z e frame.pairP
  have qp:=zhu_product_pull W Z e frame.pairQ
  have cp:=zhu_product_pull W Z e frame.pairC
  obtain ⟨cr₀,cd₀,cf⟩:=zhu_global_cert_frame W pp qp cp
  obtain ⟨ec,ed⟩:=zhu_frame_maps_unique Z (zhu_global_cert_frame_image W Z e cf) frame
  obtain ⟨F₀,fs₀⟩:=ZF.fseq_space_exists_l I W hw C
  have mw:=image_omega_kp_l e.map e.inj e.full W K' hw
  have fs':=image_fseq_l W Z e.map e.inj e.full hw mw fs₀
  have eq:F₀=F:=e.inj (Z.1.eq_of_same_members _ _ fun s=>(fs' s).trans (words s).symm)
  subst F₀
  have tr:Tree_d F T:=by
    refine ⟨fun s st=>e.mem.mp (tree.1 _ (e.mem.mpr st)),?_⟩
    intro s st t tf ts
    exact e.mem.mp (tree.2 _ (e.mem.mpr st) _ (e.mem.mpr tf) (fun u ut=>by
      obtain ⟨u₀,ut₀,rfl⟩:=(e.full t u).mp ut
      exact e.mem.mpr (ts u₀ ut₀)))
  exact ⟨cr₀,cd₀,ec,ed,cf,fs₀,tr⟩

#print axioms zhu_lower_cert_frame
end UltimateL.RouteCol
