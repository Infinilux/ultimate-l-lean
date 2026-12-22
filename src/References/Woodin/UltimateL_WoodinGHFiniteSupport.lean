import UltimateL_WoodinGHFamilyRange

/-! The flipped tree has a large section at every finite word,
even if that word has no extension to a point in its projection. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω P Q H κ F p D G S I A : M.Domain}

set_predicate GhFiniteSupport / ghFiniteSupport_m (ω P Q T F) in M :=
  ⟪∀ n x U, n ∈ ω → Fn0_d(n,ω,x) → rd_entry0_sat_l(x,U,F) → GhActive(n,P,Q,T,x,U)⟫

include Z in
theorem gh_run_node {x t b : M.Domain}
    (run : GhLabelRun (M := M) ω P κ Q H F x t)
    (zip : Td_zip_d x t b) : GhLabelNode (M := M) ω P κ Q H F p D b := by
  intro q qr i y z yf zf qf yz n m s u U V a c suc sf sy uf uy su uv na mc
  obtain ⟨yx,zt⟩ := (Td_zip_d.subset_l Z yf zf qf yz zip).mp qr
  have push {j v} (jv : Rd_entry_d j v z) : Rd_entry_d j v t :=
    jv.elim fun d h => ⟨d,h.1,zt d h.2⟩
  exact run n m s u U V a c suc sf (fun d h => yx d (sy d h)) uf (fun d h => yx d (uy d h))
    su uv (push na) (push mc)

include Z in
set_option maxHeartbeats 850000 in
theorem gh_flip_support {C : M.Domain} (hw : M.IsOmega ω) (ok : M.IsOrdinal κ)
    (tab : Fn0_d I C F) (space : Fseq_space_d J ω Q H)
    (prod : M.IsCartesianProduct J D ω p) (words : Fseq_space_d J ω D G)
    (tree : GhLabelTree (M := M) ω P κ Q H F p D G S)
    (rows : ∀ s U, Rd_entry_d s U A → GhFlipRow (M := M) ω P Q H κ F p s U)
    (lawA : GhRowLaw (M := M) ω p A) :
    GhFiniteSupport (M := M) ω p D S A := by
  intro l x U lw xf xu
  obtain ⟨n,_,X,f,Y,sf,src,maps,yw,im⟩ := rows x U xu
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K xf).2.1 (fn0_function_l K sf).2.1
  obtain ⟨m,_,xm,B,R,h⟩ := src
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K xf).2.1 (fn0_function_l K xm).2.1
  obtain ⟨j,_,xj,_,_,_,stage,enc⟩ := maps
  obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K xf).2.1 (fn0_function_l K xj).2.1
  obtain ⟨rfl,rfl,rfl⟩ := gh_stage_unique Z h stage
  obtain ⟨Y',yw',ultra,_⟩ := lawA x l U lw xf xu
  obtain rfl := Z.1.eq_of_same_members Y Y' fun y => (yw y).trans (yw' y).symm
  obtain ⟨_,c,club,_⟩ := (im Y).mp ultra.1.2.1
  obtainₛ E,law := ⟪t ∈ Y | ∃ a, rd_entry0_sat_l(a,t,f)⟫
  refine ⟨E,(im E).mpr ⟨fun t te => ((law t).mp te).1,c,club,?_⟩,?_⟩
  · intro a _ _ t at'
    exact (law t).mpr ⟨(yw t).mpr ((gh_encoder_read Z enc).mp at').2.1,a,at'⟩
  intro t te
  obtain ⟨_,a,hit⟩ := (law t).mp te
  obtain ⟨ax,good⟩ := (gh_encoder_read Z enc).mp hit
  have full : Tree_d H H := ⟨fun _ k => k,fun _ _ _ k _ => k⟩
  have ow := hw.isOrdinal K
  have run := gh_encoding_run Z hw ok tab h.1 h.2.1 ((h.2.2 a).mp ax) good xf
    (ow.transitive l lw) (ow.mem lw) space full
  obtain ⟨b,bf,z⟩ := td_zip_exists_l Z prod xf good.1
  exact ⟨good.1,b,(tree b).mpr ⟨(words b).mpr ⟨l,lw,fn0_function_l K bf⟩,
    gh_run_node Z run z⟩,bf,z⟩


set_option maxHeartbeats 1200000 in
set_predicate GhSupported / ghSupported_m (ω P F) in M using Z, J, Z.1 :=
  ⟪∃ Q H T, Formula.satisfies_isCartesianProduct_iff(Q,ω,P) ∧ fseq_space_sat_l(ω,Q,H) ∧
    Tree_d(H,T) ∧ GhFiniteSupport(ω,P,Q,T,F) ∧ GhHomLaw(ω,P,Q,H,T,F) ∧
    ∀ x, Fn0_d(ω,ω,x) → (tp_projection_sat_l(ω,ω,Q,H,T,x) ↔ GhAccept(ω,P,F,x))⟫

theorem gh_supported_flip (hw : M.IsOmega ω) (ok : M.IsOrdinal κ)
    (input : GhPresentation (M := M) ω P I F) (space : Fseq_space_d J ω Q H)
    (op : GhLocalOutput Z ω P I Q H κ F p A) : GhSupported Z ω p A := by
  obtain ⟨D,G,S,prod,words,st,label,hom,proj⟩ := op.2.2.2
  obtain ⟨_,tab⟩ := input.1
  exact ⟨D,G,S,prod,words,st,gh_flip_support Z hw ok tab space prod words label
    (fun s U su => ((op.2.1 s U).mp su).2) op.1.2.1,hom,proj⟩
#print axioms gh_run_node
#print axioms gh_flip_support
#print axioms gh_supported_flip
end UltimateL.Intro.RankMarker
