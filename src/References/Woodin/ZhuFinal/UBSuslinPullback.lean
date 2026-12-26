import UltimateL_WoodinGHClosedJoin
import UltimateL_WoodinGHWadgeTable
import UltimateL_WoodinGHSuslinNarrow
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.Wadge UltimateL.Sealing.Reduction
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- Join a single ordinary ordinal tree to a closed graph, with no OD
assumption on either tree or graph. This is the native set construction
underlying ordinary Suslin closure, not a homogeneity hypothesis. -/
theorem ordinary_join_tree {w P Q T C B e D G : M.Domain} :
    ∃ U, Tree_d G U ∧ GhJoinTree Z w P Q T C B e D G U := by
  obtainₛ U,h := ⟪b ∈ G | GhJoinNode(w,P,Q,T,C,B,e,D,b)⟫
  refine ⟨U,⟨fun b ub => ((h b).mp ub).1,?_⟩,h⟩
  intro b ub r rg rb
  exact (h r).mpr ⟨rg,fun u ur => ((h b).mp ub).2 u (fun d hd => rb d (ur d hd))⟩

set_option maxHeartbeats 1300000 in
/-- The converse of gh_join_projects, for an arbitrary real pair in the
closed graph and an actual branch of its second-real tree. -/
theorem ordinary_join_reverse {w P Q H T C B e D G U x y : M.Domain}
    (hw : M.IsOmega w) (pair : M.IsCartesianProduct J Q w P)
    (space : Fseq_space_d J w Q H) (_tree : Tree_d H T)
    (inj : M.IsSetInjectionFromTo J e Q B)
    (prod : M.IsCartesianProduct J D w B) (_words : Fseq_space_d J w D G)
    (join : GhJoinTree Z w P Q T C B e D G U)
    (xf : Fn0_d w w x) (yf : Fn0_d w w y)
    (guard : GhGuard (M:=M) w C x y)
    (yp : Tp_projection_d J w w Q H T y) :
    Tp_projection_d J w w D G U x := by
  obtain ⟨v,q,vf,qf,zip,br⟩ := (tp_zip_branch_l Z pair yf).mp yp
  obtain ⟨a,af,rec⟩ := ZF.fseq_compose_l J Z inj.1 (fn0_function_l K qf)
  obtain ⟨b,bf,bz⟩ := td_zip_exists_l Z prod xf (fn0_of_function_l K af)
  refine (tp_zip_branch_l Z prod xf).mpr ⟨a,b,fn0_of_function_l K af,bf,bz,?_⟩
  intro r rg rb
  refine (join r).mpr ⟨rg,?_⟩
  intro h hr i iw s u sf uf hf zu
  have hb : M.MemberSubset h b := fun d hd => rb d (hr d hd)
  obtain ⟨sx,ua⟩ := (Td_zip_d.subset_l Z sf uf hf zu bz).mp hb
  obtainₛ t,tc := ⟪y ↾ i⟫ using J
  obtainₛ z,zc := ⟪v ↾ i⟫ using J
  obtainₛ p,pc := ⟪q ↾ i⟫ using J
  have sub : M.MemberSubset i w := hw.transitive K i iw
  have tf := tc.isSetFunctionFromTo (fn0_function_l K yf) sub
  have zf := zc.isSetFunctionFromTo (fn0_function_l K vf) sub
  have pf := pc.isSetFunctionFromTo (fn0_function_l K qf) sub
  have ty := (ds_restrict_iff_l J tf (fn0_function_l K yf).1).mp tc
  have pp := (ds_restrict_iff_l J pf (fn0_function_l K qf).1).mp pc
  have uc := (ds_restrict_iff_l J (fn0_function_l K uf) af.1).mpr ua
  refine ⟨t,z,fn0_of_function_l K tf,fn0_of_function_l K zf,
    guard i s t iw sf sx (fn0_of_function_l K tf) ty,
    p,br p ((space p).mpr ⟨i,iw,pf⟩) pp,fn0_of_function_l K pf,
    zip.restrict_l Z tc zc pc,(fn0_function_l K uf).1.1,?_⟩
  intro j c
  rw [uc.2 j c,rec.2 j c]
  constructor
  · rintro ⟨ji,d,jd,dc⟩
    exact ⟨d,(pc.2 j d).mpr ⟨ji,jd⟩,dc⟩
  · rintro ⟨d,jd,dc⟩
    obtain ⟨ji,jq⟩ := (pc.2 j d).mp jd
    exact ⟨ji,d,jq,dc⟩

/-- Arbitrary continuous preimages of Suslin sets are Suslin, with a new
actual ordinal alphabet below the same Theta. -/
theorem suslin_preimage {w R θ P E A f I : M.Domain}
    (real : Baire_d J w R) (th : Theta J R θ) (pt : M.mem P θ)
    (index : Fseq_space_d J w w I) (cont : Cont_d J I R f)
    (ip : Ip_d J R f E A) (proj : GhOrdinaryProjection Z w P E) :
    ∃ B,M.mem B θ ∧ GhOrdinaryProjection Z w B A := by
  obtain ⟨Q,H,T,pair,space,tree,read⟩ := proj
  obtain ⟨C,law⟩ := gh_map_pair Z real index ((gh_continuous_iff_prefix_map Z real index).mp cont)
  obtain ⟨B,e,bt,_,inj⟩ := gh_packed_letters Z pair real th pt
  obtainₛ D,prod := ⟪w × B⟫ using J
  obtain ⟨G,words⟩ := ZF.fseq_space_exists_l J Z real.1 D
  obtain ⟨U,ut,join⟩ := ordinary_join_tree Z (w:=w) (P:=P) (Q:=Q) (T:=T) (C:=C) (B:=B) (e:=e) (D:=D) (G:=G)
  refine ⟨B,bt,D,G,U,prod,words,ut,?_⟩
  intro x xf
  constructor
  · intro hit
    obtain ⟨y,yf,guard,yp⟩ := gh_join_projects Z real.1 pair space inj prod words join xf hit
    exact (ip x).mpr ⟨(real.2 x).mpr (fn0_function_l K xf),y,
      (law x y xf yf).mp guard,(read y yf).mp yp⟩
  · intro xa
    obtain ⟨_,y,xy,ye⟩ := (ip x).mp xa
    have yf := fn0_of_function_l K ((real.2 y).mp (cont.1.output_mem_of_pairMember xy))
    exact ordinary_join_reverse Z real.1 pair space tree inj prod words join xf yf ((law x y xf yf).mpr xy) ((read y yf).mpr ye)

#print axioms ordinary_join_tree
#print axioms ordinary_join_reverse
#print axioms suslin_preimage
end UltimateL.HODSeat.UBScaleSource
