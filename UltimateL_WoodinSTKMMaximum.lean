import UltimateL_WoodinSTKMRows

/-! Every ordinal in the strict norm is the maximum possible last
rank at some finite observation. The injection is internal: take
the least code of such an observation, not a choice of realizations
indexed by all the ordinals. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R Q H D B X Y f α n m h s t a b c i j L P d e : M.Domain}

variable {κ v : M.Domain}

theorem gh_km_not_infinite (edges : GhKMEdges Z w R Q B X Y f α)
    (seq : GhKMSequence Z w Q H B X Y f a P L) : False := by
  obtainₛ A,law := ⟪p ∈ α | ∃ i ∈ w, ∃ b ∈ B, GhKMRow(L,i,b) ∧
    ∃ x, rd_entry0_sat_l(b,x,X) ∧ rd_entry0_sat_l(x,p,f)⟫
  obtain ⟨o,_,ow⟩ := edges.omega.1.1
  obtain ⟨u,hu,row⟩ := gh_km_limit_row Z seq edges ow
  obtain ⟨z,zr,uz⟩ := edges.src.2.2 u hu
  obtain ⟨r,ra,zr'⟩ := edges.rank.2.2 z zr
  obtain ⟨p,pa,least⟩ := KP.mem_minimal_exists_d K
    ⟨r,(law r).mpr ⟨ra,o,ow,u,hu,row,z,uz,zr'⟩⟩
  obtain ⟨_,i,iw,b,hb,ib,x,bx,xp⟩ := (law p).mp pa
  obtain ⟨j,ij,jw⟩ := edges.omega.1.2 i iw
  obtain ⟨c,hc,jc⟩ := gh_km_limit_row Z seq edges jw
  obtain ⟨y,by',cy⟩ := gh_km_limit_glue Z seq edges ij jw hb hc ib jc
  obtain ⟨q,qa,yq⟩ := edges.rank.2.2 y (edges.src.output_mem_of_pairMember cy)
  exact least q ((law q).mpr ⟨qa,j,jw,c,hc,jc,y,cy,yq⟩) (edges.lower b x y p q bx by' xp yq)

set_predicate GhKMMaximum / ghKMMaximum_m (w Q H B X Y f s a) in M :=
  ⟪GhKMEnd(w,Q,H,B,X,Y,f,s,a) ∧ ∀ b, a ∈ b → ¬ GhKMEnd(w,Q,H,B,X,Y,f,s,b)⟫

theorem gh_km_maximum (edges : GhKMEdges Z w R Q B X Y f α)
    (dc : Dc_d J w) (space : Fseq_space_d J w Q H) (ss : Fseq_space_d J w H D)
    (ha : M.mem a α) : ∃ s, M.mem s D ∧ GhKMMaximum (M:=M) w Q H B X Y f s a := by
  apply Classical.byContradiction
  intro no
  have more s (sd : M.mem s D) (end' : GhKMEnd (M:=M) w Q H B X Y f s a) :
      ∃ b, M.mem a b ∧ GhKMEnd (M:=M) w Q H B X Y f s b := by
    apply Classical.byContradiction
    intro bad
    exact no ⟨s,sd,end',fun b ab h => bad ⟨b,ab,h⟩⟩
  obtain ⟨P,L,seq⟩ := gh_km_missing_sequence Z edges dc space ss ha more
  exact gh_km_not_infinite Z edges seq

set_predicate GhKMIndex / ghKMIndex_m (w Q H B X Y f D v a i) in M :=
  ⟪∃ s ∈ D, rd_entry0_sat_l(s,i,v) ∧ GhKMMaximum(w,Q,H,B,X,Y,f,s,a)⟫

theorem gh_km_cardinal (edges : GhKMEdges Z w R Q B X Y f α)
    (dc : Dc_d J w) (ord : M.IsOrdinal α) (space : Fseq_space_d J w Q H)
    (inf : M.IsInfiniteCardinal J w κ) (size : M.CardinalLessOrEqual J Q κ) :
    M.CardinalLessOrEqual J α κ := by
  obtain ⟨D,ss⟩ := ZF.fseq_space_exists_l J Z edges.omega H
  obtain ⟨v,inj⟩ := ZF.fseq_bound_l J Z edges.omega inf
    (ZF.fseq_bound_l J Z edges.omega inf size space) ss
  obtainₛ (point) F,ff,get := ⟪a ∈ α ↦ i ∈ κ | i ∈ κ ∧ GhKMIndex(w,Q,H,B,X,Y,f,D,v,a,i) ∧
    ∀ j ∈ i, ¬ GhKMIndex(w,Q,H,B,X,Y,f,D,v,a,j)⟫ using J
  case total =>
    intro a ha
    obtain ⟨s,sd,max⟩ := gh_km_maximum Z edges dc space ss ha
    obtain ⟨i,ik,si⟩ := inj.1.2.2 s sd
    obtainₛ C,cut := ⟪j ∈ κ | GhKMIndex(w,Q,H,B,X,Y,f,D,v,a,j)⟫
    obtain ⟨j,jc,first⟩ := KP.mem_minimal_exists_d K ⟨i,(cut i).mpr ⟨ik,s,sd,si,max⟩⟩
    obtain ⟨jk,jm⟩ := (cut j).mp jc
    exact ⟨j,jk,jm,fun k kj h => first k ((cut k).mpr ⟨inf.1.1.transitive j jk k kj,h⟩) kj⟩
  case unique =>
    rintro a _ i j ⟨ik,im,low⟩ ⟨jk,jm,lower⟩
    rcases inf.1.1.compare_eq_l Z.1 ik jk with eq|lt|gt
    · exact eq
    · exact (lower i lt im).elim
    exact (low j gt jm).elim
  refine ⟨F,ff,?_⟩
  intro a b i ai bi
  obtain ⟨ha,_,⟨s,_,si,sa,am⟩,_⟩ := (get a i).mp ai
  obtain ⟨hb,_,⟨t,_,ti,tb,bm⟩,_⟩ := (get b i).mp bi
  obtain rfl := inj.2 s t i si ti
  rcases ord.compare_eq_l Z.1 ha hb with eq|lt|gt
  · exact eq
  · exact (am b lt tb).elim
  exact (bm a gt sa).elim

#print axioms gh_km_not_infinite
#print axioms gh_km_maximum
#print axioms gh_km_cardinal
end UltimateL.Intro.RankMarker
