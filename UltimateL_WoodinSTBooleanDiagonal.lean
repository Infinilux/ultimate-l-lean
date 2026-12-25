import UltimateL_WoodinGHInfinitaryTree
import UltimateL_WoodinGHSmallCharts
import UltimateL_WoodinSTCellBound

/-! A direct diagonal against all δ-sized Boolean rows, δ < Θ.
The five fields are charted separately by Moschovakis coding. This
does not require an ordinal pairing operation bounded below δ. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R θ δ S A X H L B q F G U : M.Domain}

private set_predicate GhSTFive / ghSTFive_m (w R F G U r X H L B q) in M using Z, Z.1, J :=
  ⟪∃ a ∈ R, ∃ b ∈ R, ∃ c ∈ R, ∃ d ∈ R, ∃ s ∈ R, ∃ t ∈ R, ∃ u ∈ R, ∃ v ∈ R,
    GhSplit(w,r,a,b) ∧ GhSplit(w,a,c,d) ∧ GhSplit(w,b,s,t) ∧ GhSplit(w,t,u,v) ∧
    rd_entry0_sat_l(c,X,F) ∧ rd_entry0_sat_l(d,H,G) ∧ rd_entry0_sat_l(s,L,F) ∧
    rd_entry0_sat_l(u,B,U) ∧ rd_entry0_sat_l(v,q,G)⟫

private theorem gh_st_five_eq {r X' H' L' B' q' : M.Domain} (hw : M.IsOmega w)
    (ff : M.IsSetFunction J F) (gf : M.IsSetFunction J G) (uf : M.IsSetFunction J U)
    (code : GhSTFive Z w R F G U r X H L B q)
    (other : GhSTFive Z w R F G U r X' H' L' B' q') :
    X=X' ∧ H=H' ∧ L=L' ∧ B=B' ∧ q=q' := by
  obtain ⟨a,_,b,_,c,_,d,_,s,_,t,_,u,_,v,_,ab,cd,st,uv,cx,dh,sl,ub,vq⟩ := code
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ab',cd',st',uv',cx',dh',sl',ub',vq'⟩ := other
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z hw ab ab'
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z hw cd cd'
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z hw st st'
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z hw uv uv'
  exact ⟨ff.2 c X X' cx cx',gf.2 d H H' dh dh',ff.2 s L L' sl sl',
    uf.2 u B B' ub ub',gf.2 v q q' vq vq'⟩

private theorem gh_st_row_chart (real : Baire_d J w R) (ad : AD_d J)
    (th : Theta J R θ) (inf : M.IsInfiniteCardinal J w δ) (lt : M.mem δ θ)
    (words : Fseq_space_d J w w S) :
    ∃ F G U, M.IsSetFunction J F ∧ M.IsSetFunction J G ∧ M.IsSetFunction J U ∧
      ∀ X H L B q, GhLocalBooleanRow (M:=M) δ S X H L B q →
        ∃ r, M.mem r R ∧ GhSTFive Z w R F G U r X H L B q := by
  have same := ZF.exists_inclusionInjection Z J (show M.MemberSubset δ δ from fun _ => id)
  obtainₛ P,pair := ⟪δ × δ⟫ using J
  obtainₛ T,prod := ⟪δ × S⟫ using J
  obtain ⟨F,ff,f⟩ := gh_small_powerset Z real th ad lt same
  obtain ⟨G,gf,g⟩ := gh_small_powerset Z real th ad lt (ZF.infinite_product_l J Z real.1 inf same same pair)
  obtain ⟨U,uf,h⟩ := gh_small_powerset Z real th ad lt (ZF.infinite_product_l J Z real.1 inf same
    (ZF.fseq_bound_l J Z real.1 inf inf.2 words) prod)
  refine ⟨F,G,U,ff,gf,uf,?_⟩
  intro X H L B q row
  have xs := row.graph.nodes
  obtain ⟨c,cr,cx⟩ := f X xs
  obtain ⟨s,sr,sl⟩ := f L (fun a al => xs a (row.graph.neg a al))
  obtain ⟨d,dr,dh⟩ := g H (by
    intro t th'
    obtain ⟨v,vx,u,ux,tag⟩ := row.graph.edges t th'
    exact (pair t).mpr ⟨v,xs v vx,u,xs u ux,tag⟩)
  obtain ⟨u,ur,ub⟩ := h B (by
    intro t tb
    obtain ⟨v,vx,z,zs,tag⟩ := row.graph.labels t tb
    exact (prod t).mpr ⟨v,xs v vx,z,zs,tag⟩)
  obtain ⟨v,vr,vq⟩ := g q (by
    intro t tq
    obtain ⟨i,hi,z,zx,tag⟩ := row.table t tq
    exact (pair t).mpr ⟨i,hi,z,xs z zx,tag⟩)
  obtain ⟨a,ar,cd⟩ := gh_split_pair Z real cr dr
  obtain ⟨t,tr,uv⟩ := gh_split_pair Z real ur vr
  obtain ⟨b,br,st⟩ := gh_split_pair Z real sr tr
  obtain ⟨r,rr,ab⟩ := gh_split_pair Z real ar br
  exact ⟨r,rr,a,ar,b,br,c,cr,d,dr,s,sr,t,tr,u,ur,v,vr,ab,cd,st,uv,cx,dh,sl,ub,vq⟩

def GhSTNotRow (w R δ S A : M.Domain) : Prop :=
  ∀ X H L B q, GhLocalBooleanRow (M:=M) δ S X H L B q →
    ¬ ∀ x, M.mem x R → (M.mem x A ↔ GhBooleanRowHit Z X H L B q x w)

theorem gh_st_boolean_diagonal (real : Baire_d J w R) (ad : AD_d J)
    (th : Theta J R θ) (inf : M.IsInfiniteCardinal J w δ) (lt : M.mem δ θ)
    (words : Fseq_space_d J w w S) : ∃ A, M.MemberSubset A R ∧ GhSTNotRow Z w R δ S A := by
  obtain ⟨F,G,U,ff,gf,uf,chart⟩ := gh_st_row_chart Z real ad th inf lt words
  obtainₛ D,cut := ⟪r ∈ R | ¬ ∃ X H L B q, GhSTFive(w,R,F,G,U,r,X,H,L,B,q) ∧
    GhBooleanRowHit(X,H,L,B,q,r,w)⟫
  refine ⟨D,fun r rd => ((cut r).mp rd).1,?_⟩
  intro X H L B q row eq
  obtain ⟨r,rr,code⟩ := chart X H L B q row
  have no : ¬ M.mem r D := fun rd =>
    ((cut r).mp rd).2 ⟨X,H,L,B,q,code,(eq r rr).mp rd⟩
  apply no
  refine (cut r).mpr ⟨rr,?_⟩
  rintro ⟨_,_,_,_,_,other,hit⟩
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := gh_st_five_eq Z real.1 ff gf uf code other
  exact no ((eq r rr).mpr hit)

#print axioms gh_st_boolean_diagonal
end UltimateL.Intro.RankMarker
