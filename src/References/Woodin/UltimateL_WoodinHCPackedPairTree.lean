import UltimateL_WoodinHCPackedAnchor
import UltimateL_WoodinHCAtomicFibre
import UltimateL_WoodinHCGuardTrack
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedTags

/-! Exact signed E tree pullback for two fixed numerical rows of the
actual packed chart c. Neither raw real name is a parameter: both
are decoded from that same c. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative
open Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate GhPCDigit / ghPCDigit_m (q k a) in M :=
  ⟪∃ v p, rd_entry0_sat_l(k,v,q) ∧ kpair0_sat_l(v,a,p)⟫

set_predicate GhPCPairDigit / ghPCPairDigit_m (q n d) in M :=
  ⟪∃ u a p γ, rd_entry0_sat_l(n,u,q) ∧ kpair0_sat_l(u,a,p) ∧ kpair0_sat_l(p,d,γ)⟫

set_predicate GhPCWord / ghPCWord_m (f g i j q) in M :=
  ⟪∀ n d k l a b, GhPCPairDigit(q,n,d) →
    rd_entry0_sat_l(k,i,f) → rd_entry0_sat_l(k,n,g) → GhPCDigit(q,k,a) →
    rd_entry0_sat_l(l,j,f) → rd_entry0_sat_l(l,n,g) → GhPCDigit(q,l,b) →
    rd_entry0_sat_l(d,a,f) ∧ rd_entry0_sat_l(d,b,g)⟫

set_predicate GhPCTree / ghPCTree_m (w P Q G T f g i j S) in M using I, Z.1 :=
  ⟪∀ q, q ∈ S ↔ q ∈ G ∧ GhPCWord(f,g,i,j,q) ∧
    ∃ n ∈ w, Formula.satisfies_isFunctionFromTo_iff(q,n,Q) ∧
      ∃ t ∈ T, Formula.satisfies_isRightFunctionProjection_iff(t,q,n,P)⟫

private theorem gh_pc_entry_mono {a b i v : M.Domain}
    (ab : M.MemberSubset a b) (r : Rd_entry_d i v a) : Rd_entry_d i v b :=
  r.elim fun p hp => ⟨p,hp.1,ab p hp.2⟩

private theorem gh_pc_word_mono {f g i j q r : M.Domain}
    (sub : M.MemberSubset r q) (ok : GhPCWord f g i j q) : GhPCWord f g i j r := by
  rintro n d k l a b ⟨u,d₀,p,γ,nu,ud,pd⟩ ki kn ⟨x,x',kx,ax⟩ lj ln ⟨y,y',ly,by'⟩
  exact ok n d k l a b ⟨u,d₀,p,γ,gh_pc_entry_mono sub nu,ud,pd⟩
    ki kn ⟨x,x',gh_pc_entry_mono sub kx,ax⟩ lj ln ⟨y,y',gh_pc_entry_mono sub ly,by'⟩

include Z in
private theorem gh_pc_right_sub {m n r q s t P : M.Domain}
    (sub : M.MemberSubset r q)
    (rs : M.IsRightFunctionProjection I s r m P)
    (qt : M.IsRightFunctionProjection I t q n P) : M.MemberSubset s t := by
  intro p hp
  obtain ⟨k,v,kv⟩ := rs.1.1.1 p hp
  obtain ⟨u,a,ku,uv⟩ := (rs.2 k v).mp ⟨p,kv,hp⟩
  obtain ⟨p',kv',ht⟩ := (qt.2 k v).mpr ⟨u,a,gh_pc_entry_mono sub ku,uv⟩
  exact kpair_unique_l M Z.1 kv' kv ▸ ht

theorem gh_packed_pair_tree {w P Q F G T f g i j : M.Domain}
    (prod : M.IsCartesianProduct I Q w P)
    (fs : Fseq_space_d I w P F) (gs : Fseq_space_d I w Q G)
    (tree : Tree_d (M := M) F T) :
    ∃ S, Tree_d (M := M) G S ∧ GhPCTree Z w P Q G T f g i j S := by
  obtainₛ S, read := ⟪q ∈ G | GhPCWord(f,g,i,j,q) ∧
    ∃ n ∈ w, Formula.satisfies_isFunctionFromTo_iff(q,n,Q) ∧
      ∃ t ∈ T, Formula.satisfies_isRightFunctionProjection_iff(t,q,n,P)⟫ using I
  refine ⟨S,⟨fun q h => ((read q).mp h).1,?_⟩,read⟩
  intro q qs r rg sub
  obtain ⟨_,ok,_,_,_,t,tt,qt⟩ := (read q).mp qs
  obtain ⟨n,nw,rf⟩ := (gs r).mp rg
  obtain ⟨s,rs⟩ := tp_right_l I Z prod rf
  exact (read r).mpr ⟨rg,gh_pc_word_mono sub ok,n,nw,rf,s,
    tree.2 t tt s ((fs s).mpr ⟨n,nw,rs.1⟩) (gh_pc_right_sub Z sub rs qt),rs⟩

include Z in
private theorem gh_packed_pair_branch {w P Q F G T f g i j S q t : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d I w P F) (gs : Fseq_space_d I w Q G)
    (read : GhPCTree Z w P Q G T f g i j S)
    (qf : M.IsSetFunctionFromTo I q w Q) (qt : M.IsRightFunctionProjection I t q w P) :
    Branch_d (M := M) G S q ↔ Branch_d (M := M) F T t ∧ GhPCWord f g i j q := by
  constructor
  · intro qb
    constructor
    · apply (tree_branch_l I Z hw fs qt.1).mpr
      intro n nw
      obtain ⟨r,rf,cut,_⟩ := ds_prefix_l I Z hw qf nw
      have sub := (ds_restrict_iff_l I rf qf.1).mp cut
      obtain ⟨_,_,m,_,rf',s,tt,rs⟩ := (read r).mp (qb r ((gs r).mpr ⟨n,nw,rf⟩) sub)
      obtain rfl : m = n := Structure.IsDomainOf.eq Z.1 rf'.2.1 rf.2.1
      exact ⟨s,tt,(ds_restrict_iff_l I rs.1 qt.1.1).mpr (gh_pc_right_sub Z sub rs qt)⟩
    · rintro n d k l a b ⟨u,d₀,p,γ,nu,ud,pd⟩ ki kn ⟨x,x',kx,ax⟩ lj ln ⟨y,y',ly,by'⟩
      let reads := [(n,u),(k,x),(l,y)]
      have bound : ∀ r ∈ reads, Rd_entry_d r.1 r.2 q := by
        intro r h
        simp [reads] at h
        rcases h with h | h | h
        · subst r; exact nu
        · subst r; exact kx
        · subst r; exact ly
      obtain ⟨s,st,_,all⟩ := branch_prefix_contains_reads Z hw gs qf qb reads bound
      have sn := all (n,u) (by simp [reads])
      have sk := all (k,x) (by simp [reads])
      have sl := all (l,y) (by simp [reads])
      exact ((read s).mp st).2.1 n d k l a b ⟨u,d₀,p,γ,sn,ud,pd⟩
        ki kn ⟨x,x',sk,ax⟩ lj ln ⟨y,y',sl,by'⟩
  · rintro ⟨tb,ok⟩ r rg sub
    obtain ⟨n,nw,rf⟩ := (gs r).mp rg
    have rs (s : M.Domain) (tf : M.IsSetFunctionFromTo I s n P)
        (cut : M.IsRestrictionOf I s t n) : M.IsRightFunctionProjection I s r n P := by
      have cut' := (ds_restrict_iff_l I rf qf.1).mpr sub
      refine ⟨tf, fun k v => ⟨?_,?_⟩⟩
      · intro kv
        obtain ⟨kn,kt⟩ := (cut.2 k v).mp kv
        obtain ⟨u,a,ku,uv⟩ := (qt.2 k v).mp kt
        exact ⟨u,a,(cut'.2 k u).mpr ⟨kn,ku⟩,uv⟩
      · rintro ⟨u,a,ku,uv⟩
        obtain ⟨kn,kq⟩ := (cut'.2 k u).mp ku
        exact (cut.2 k v).mpr ⟨kn,(qt.2 k v).mpr ⟨u,a,kq,uv⟩⟩
    obtain ⟨s,st,cut⟩ := (tree_branch_l I Z hw fs qt.1).mp tb n nw
    have tf := cut.isSetFunctionFromTo qt.1 ((hw.isOrdinal K).transitive.memberSubset nw)
    exact (read r).mpr ⟨rg,gh_pc_word_mono sub ok,n,nw,rf,s,st,rs s tf cut⟩

/-- Exact preimage of the original E tree under the pairing of two
numerical rows of the actual packed chart real. -/
theorem gh_packed_pair_tree_projection {w δ P Q F G T f g i j : M.Domain}
    (hw : M.IsOmega w) (pP : M.IsCartesianProduct I P w δ)
    (prod : M.IsCartesianProduct I Q w P)
    (fs : Fseq_space_d I w P F) (gs : Fseq_space_d I w Q G)
    (tree : Tree_d (M := M) F T) (idx : Kc_index_d I w f g)
    (iw : M.mem i w) (jw : M.mem j w) :
    ∃ S, Tree_d (M := M) G S ∧ GhPCTree Z w P Q G T f g i j S ∧ ∀ c,
      Tp_projection_d I w w Q G S c ↔ Fn0_d w w c ∧
        ∃ a b d, GhPackedRow w f g c i a ∧ GhPackedRow w f g c j b ∧
          GhCodePair w f g a b d ∧ Tp_projection_d I w w P F T d := by
  obtain ⟨S,st,read⟩ := gh_packed_pair_tree Z prod fs gs tree
  refine ⟨S,st,read,fun c => ?_⟩
  constructor
  · rintro ⟨q,qf,qb,cp⟩
    obtain ⟨t,qt⟩ := tp_right_l I Z prod qf
    obtain ⟨tb,ok⟩ := (gh_packed_pair_branch Z hw fs gs read qf qt).mp qb
    obtain ⟨l,lp⟩ := tp_left_l I Z pP
    obtain ⟨d,df,dt⟩ := ZF.fseq_compose_l I Z lp.1 qt.1
    have dp := (lp.projection_l I Z qt.1).mp dt
    have cf := fn0_of_function_l K cp.1
    obtain ⟨a,ra⟩ := gh_packed_row_exists Z hw idx cf iw
    obtain ⟨b,rb⟩ := gh_packed_row_exists Z hw idx cf jw
    refine ⟨cf,a,b,d,ra,rb,⟨fn0_of_function_l K df,?_⟩,t,qt.1,tb,dp⟩
    intro n nw x xw y yw z zw nx ny nz
    obtain ⟨k,_,ki,kn,kx⟩ := (ra.2 n nw x xw).mp nx
    obtain ⟨l,_,lj,ln,ly⟩ := (rb.2 n nw y yw).mp ny
    obtain ⟨u,a',ku,ux⟩ := (cp.2 k x).mp kx
    obtain ⟨v,b',lv,vy⟩ := (cp.2 l y).mp ly
    obtain ⟨p,γ,np,pz⟩ := (dp.2 n z).mp nz
    obtain ⟨s,e,ns,sp⟩ := (qt.2 n p).mp np
    exact ok n z k l x y ⟨s,e,p,γ,ns,sp,pz⟩ ki kn ⟨u,a',ku,ux⟩ lj ln ⟨v,b',lv,vy⟩
  · rintro ⟨cf,a,b,d,ra,rb,pair,t,tf,tb,dp⟩
    obtain ⟨q,fq,zip⟩ := td_zip_exists_l Z prod cf (fn0_of_function_l K tf)
    have qf := fn0_function_l K fq
    have cF := fn0_function_l K cf
    have cp : M.IsLeftFunctionProjection I c q w w := by
      refine ⟨cF,fun n x => ⟨?_,?_⟩⟩
      · intro nx
        obtain ⟨p,_,np⟩ := tf.2.2 n (cF.input_mem_of_pairMember nx)
        obtain ⟨u,ux⟩ := I.total x p
        exact ⟨u,p,(zip n u).mpr ⟨x,p,nx,np,ux⟩,ux⟩
      · rintro ⟨u,p,nu,ux⟩
        obtain ⟨x',p',nx,_,ux'⟩ := (zip n u).mp nu
        exact (kpair_injective_l M ux' ux).1 ▸ nx
    have qt : M.IsRightFunctionProjection I t q w P := by
      refine ⟨tf,fun n p => ⟨?_,?_⟩⟩
      · intro np
        obtain ⟨x,_,nx⟩ := cF.2.2 n (tf.input_mem_of_pairMember np)
        obtain ⟨u,ux⟩ := I.total x p
        exact ⟨u,x,(zip n u).mpr ⟨x,p,nx,np,ux⟩,ux⟩
      · rintro ⟨u,x,nu,ux⟩
        obtain ⟨x',p',_,np,ux'⟩ := (zip n u).mp nu
        exact (kpair_injective_l M ux' ux).2 ▸ np
    have ok : GhPCWord f g i j q := by
      rintro n z k l x y ⟨u,u',p,γ,nu,up,pz⟩ ki kn ⟨v,v',kv,vx⟩ lj ln ⟨s,s',ls,sy⟩
      have nw := qf.input_mem_of_pairMember nu
      have np := (qt.2 n p).mpr ⟨u,u',nu,up⟩
      have nz := (dp.2 n z).mpr ⟨p,γ,np,pz⟩
      have kx := (cp.2 k x).mpr ⟨v,v',kv,vx⟩
      have ly := (cp.2 l y).mpr ⟨s,s',ls,sy⟩
      have ⟨kw,xw⟩ := cf.bound_l kx
      have ⟨lw,yw⟩ := cf.bound_l ly
      have nx := (ra.2 n nw x xw).mpr ⟨k,kw,ki,kn,kx⟩
      have ny := (rb.2 n nw y yw).mpr ⟨l,lw,lj,ln,ly⟩
      exact pair.2 n nw x xw y yw z (pair.1.bound_l nz).2 nx ny nz
    exact ⟨q,qf,(gh_packed_pair_branch Z hw fs gs read qf qt).mpr ⟨tb,ok⟩,cp⟩

#print axioms gh_packed_pair_tree_projection


/-- The exact packed-row pullback is OD when its source is OD. The
finite-word equation has no packed chart real among its parameters. -/
theorem gh_packed_pair_tree_od {w δ P Q G T f g i j S : M.Domain}
    (hw : M.IsOmega w) (oδ : M.IsOrdinal δ)
    (pP : M.IsCartesianProduct I P w δ) (prod : M.IsCartesianProduct I Q w P)
    (gs : Fseq_space_d I w Q G)
    (iw : M.mem i w) (jw : M.mem j w)
    (of : Od_d (M := M) f) (og : Od_d (M := M) g) (ot : Od_d (M := M) T)
    (read : GhPCTree Z w P Q G T f g i j S) : Od_d (M := M) S := by
  let ow := hw.isOrdinal K
  have oW : Ob_d (M := M) w w := ob_parameter_l Z w
  have oP := ob_product_l Z w oW (ob_ordinal_l Z w oδ) pP
  have oQ := ob_product_l Z w oW oP prod
  have oI := ob_ordinal_l Z w (ow.mem iw)
  have oJ := ob_ordinal_l Z w (ow.mem jw)
  let seg : UnarySchema 2 := ⟨closedₛ fseq_space_m (𝒞 := kpair_convention_l) (.bound 1) (.bound 2) .newest⟩
  let η : Env M 2 := ⟨fun k => [w,Q].get k,fun _ => w⟩
  have oG : Ob_d (M := M) w G := by
    refine ob_closed_l Z w seg η (Fin.cases oW (Fin.cases oQ (fun k => k.elim0))) ?_
    intro U
    have r : seg.denote η U ↔ Fseq_space_d I w Q U := by
      simp only [seg,schema_read,fseq_space_sat_l I Z.1]
      rfl
    exact r.trans ⟨fun h => Z.1.eq_of_same_members U G (fun q => (h q).trans (gs q).symm),
      fun eq => eq.symm ▸ gs⟩
  let ψ : UnarySchema 9 := ⟨closedₛ ghPCTree_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) .newest⟩
  let ρ : Env M 9 := ⟨fun k => [w,P,Q,G,T,f,g,i,j].get k,fun _ => w⟩
  have oS : Ob_d (M := M) w S := by
    refine ob_closed_l Z w ψ ρ (Fin.cases oW (Fin.cases oP (Fin.cases oQ (Fin.cases oG
      (Fin.cases (ob_of_od_l Z w ot) (Fin.cases (ob_of_od_l Z w of)
        (Fin.cases (ob_of_od_l Z w og) (Fin.cases oI (Fin.cases oJ (fun k => k.elim0)))))))))) ?_
    intro U
    have r : ψ.denote ρ U ↔ GhPCTree Z w P Q G T f g i j U := by
      simp only [ψ,schema_read,ghPCTree_sat_l Z]
      rfl
    exact r.trans ⟨fun h => Z.1.eq_of_same_members U S (fun q => (h q).trans (read q).symm),
      fun eq => eq.symm ▸ read⟩
  exact (ob_ordinal_parameter_l Z ow).mp oS

/-- The fixed (i,j) atom of the packed chart has a signed OD tree,
provided the signed E tree is known. Its two actual raw names vary
with the packed chart. This is one atom, not the full chart test. -/
theorem gh_hc_packed_pair_od_section {w δ P Q F G T f g i j E R : M.Domain}
    (side : Bool)
    (hw : M.IsOmega w) (oδ : M.IsOrdinal δ)
    (pP : M.IsCartesianProduct I P w δ) (prod : M.IsCartesianProduct I Q w P)
    (fs : Fseq_space_d I w P F) (gs : Fseq_space_d I w Q G)
    (tree : Tree_d (M := M) F T) (idx : Kc_index_d I w f g)
    (iw : M.mem i w) (jw : M.mem j w)
    (of : Od_d (M := M) f) (og : Od_d (M := M) g) (ot : Od_d (M := M) T)
    (real : Baire_d I w R) {HC : M.Domain → Prop}
    (trans : ∀ x, HC x → ∀ y, M.mem y x → HC y)
    (cover : ∀ b, M.mem b R → HC b) (wH : HC w) (fH : HC f) (gH : HC g)
    (present : ∀ c, Fn0_d w w c →
      (Tp_projection_d I w w P F T c ↔ if side then M.mem c E else ¬ M.mem c E)) :
    ∃ S, Tree_d (M := M) G S ∧ Od_d (M := M) S ∧ ∀ c,
      Tp_projection_d I w w Q G S c ↔ M.mem c R ∧ ∃ a b,
        GhPackedRow w f g c i a ∧ GhPackedRow w f g c j b ∧
          Kh_truth_d E HC (if side then hc_name_edge else .neg hc_name_edge)
            (fun k => [a,b,w,f,g].get k) := by
  obtain ⟨S,st,read,law⟩ := gh_packed_pair_tree_projection Z hw pP prod fs gs tree idx iw jw
  obtain ⟨B,_,eRead⟩ := hc_name_edges Z (ω := w) (R := R) (f := f) (g := g) (E := E)
  have os := gh_packed_pair_tree_od Z hw oδ pP prod gs iw jw of og ot read
  have proj (a b : M.Domain) (fa : Fn0_d w w a) (fb : Fn0_d w w b) :
      (∃ d, GhCodePair w f g a b d ∧ Tp_projection_d I w w P F T d) ↔
        Kh_truth_d E HC (if side then hc_name_edge else .neg hc_name_edge)
          (fun k => [a,b,w,f,g].get k) := by
    have aR := (real.2 a).mpr (fn0_function_l K fa)
    have bR := (real.2 b).mpr (fn0_function_l K fb)
    have edge : Kh_truth_d E HC hc_name_edge (fun k => [a,b,w,f,g].get k) ↔
        ∃ d, GhCodePair w f g a b d ∧ M.mem d E :=
      (hc_name_edge_truth Z trans real cover wH fH gH eRead a b aR bR).trans
        ((eRead a b).trans (and_iff_right aR) |>.trans (and_iff_right bR))
    obtain ⟨d,dp,uniq⟩ := gh_fibre_pair_exists_unique Z hw idx fa fb
    have dp' : (∃ c, GhCodePair w f g a b c ∧ Tp_projection_d I w w P F T c) ↔
        (if side then M.mem d E else ¬ M.mem d E) := by
      constructor
      · rintro ⟨c,cp,ct⟩
        exact uniq c cp ▸ (present c cp.1).mp ct
      · intro data
        exact ⟨d,dp,(present d dp.1).mpr data⟩
    have atom := edge.trans (show (∃ c, GhCodePair w f g a b c ∧ M.mem c E) ↔ M.mem d E from
      ⟨fun ⟨c,cp,ce⟩ => uniq c cp ▸ ce,fun de => ⟨d,dp,de⟩⟩)
    cases side
    · exact dp'.trans (not_congr atom).symm
    · exact dp'.trans atom.symm
  refine ⟨S,st,os,fun c => (law c).trans ?_⟩
  constructor
  · rintro ⟨cf,a,b,d,ra,rb,dp,dt⟩
    exact ⟨(real.2 c).mpr (fn0_function_l K cf),a,b,ra,rb,(proj a b ra.1 rb.1).mp ⟨d,dp,dt⟩⟩
  · rintro ⟨cr,a,b,ra,rb,hit⟩
    obtain ⟨d,dp,dt⟩ := (proj a b ra.1 rb.1).mpr hit
    exact ⟨fn0_of_function_l K ((real.2 c).mp cr),a,b,d,ra,rb,dp,dt⟩

#print axioms gh_hc_packed_pair_od_section

/-- Construct the fresh charts and finite spaces *in HOD*, then
transfer the same sets. Neither the parameter E nor a branch is
needed to construct the ordinal label chart. -/
private theorem gh_hod_packed_pair_coordinates {w δ P : M.Domain}
    (hw : M.IsOmega w) (oδ : M.IsOrdinal δ) (pP : M.IsCartesianProduct I P w δ) :
    ∃ η c Q G Q' G', M.IsOrdinal η ∧ M.IsSetBijectionFromTo I c P η ∧
      M.IsCartesianProduct I Q w P ∧ Fseq_space_d I w Q G ∧
      M.IsCartesianProduct I Q' w η ∧ Fseq_space_d I w Q' G' ∧
      Od_d (M := M) c ∧ Od_d (M := M) Q' ∧ Od_d (M := M) G' := by
  let H := hod_model_l Z
  let W := ZFC.models_zf_l (hod_zfc Z)
  let J := kp_pair_l (ZF.modelsKP W)
  let e : FullMap H M :=
    ⟨Subtype.val,fun _ _ h => Subtype.ext h,fun b y =>
      ⟨fun h => ⟨⟨y,hod_transitive_l b.property h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  obtain ⟨u,hu⟩ := ZF.exists_omega W
  have hw' := image_omega_kp_l e.map e.inj e.full W K hu
  obtain rfl : e.map u = w := hw'.eq_l Z.1 hw
  let a : H.Domain := ⟨δ,hod_ordinal_l Z oδ⟩
  have oa : H.IsOrdinal a := (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr oδ
  obtain ⟨B,pB⟩ := ZF.exists_cartesianProduct W J u a
  have pB' : M.IsCartesianProduct I B.val (e.map u) δ := image_product_l e.map e.inj e.full pB
  obtain rfl : P = B.val := Z.1.eq_of_same_members P B.val (fun x => (pP x).trans (pB' x).symm)
  obtain ⟨η,C,oη,bc⟩ := hc_ordinal_product_chart W (hu.isOrdinal (ZF.modelsKP W)) oa pB
  obtain ⟨Q,old⟩ := ZF.exists_cartesianProduct W J u B
  obtain ⟨Q',new⟩ := ZF.exists_cartesianProduct W J u η
  obtain ⟨G,gs⟩ := ZF.fseq_space_exists_l J W hu Q
  obtain ⟨G',gs'⟩ := ZF.fseq_space_exists_l J W hu Q'
  exact ⟨η.val,C.val,Q.val,G.val,Q'.val,G'.val,
    (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mp oη,
    KP.kp_bijection_image_l (ZF.modelsKP W) K e.map e.inj e.full bc,
    image_product_l e.map e.inj e.full old,image_fseq_l W Z e.map e.inj e.full hu hw' gs,
    image_product_l e.map e.inj e.full new,image_fseq_l W Z e.map e.inj e.full hu hw' gs',
    hod_od_l C.property,hod_od_l Q'.property,hod_od_l G'.property⟩


/-- Exact signed OD tree on omega times one actual ordinal for the
(i,j)-th packed chart edge. A signed E tree is still an input. -/
theorem gh_hc_packed_pair_ordinal_section {w δ P F T f g i j E R : M.Domain}
    (side : Bool)
    (hw : M.IsOmega w) (oδ : M.IsOrdinal δ)
    (pP : M.IsCartesianProduct I P w δ) (fs : Fseq_space_d I w P F)
    (tree : Tree_d (M := M) F T) (idx : Kc_index_d I w f g)
    (iw : M.mem i w) (jw : M.mem j w)
    (of : Od_d (M := M) f) (og : Od_d (M := M) g) (ot : Od_d (M := M) T)
    (real : Baire_d I w R) {HC : M.Domain → Prop}
    (trans : ∀ x, HC x → ∀ y, M.mem y x → HC y)
    (cover : ∀ b, M.mem b R → HC b) (wH : HC w) (fH : HC f) (gH : HC g)
    (present : ∀ c, Fn0_d w w c →
      (Tp_projection_d I w w P F T c ↔ if side then M.mem c E else ¬ M.mem c E)) :
    ∃ η Q' G' U, M.IsOrdinal η ∧ M.IsCartesianProduct I Q' w η ∧ Fseq_space_d I w Q' G' ∧
      Tree_d (M := M) G' U ∧ Od_d (M := M) U ∧ ∀ c,
        Tp_projection_d I w w Q' G' U c ↔ M.mem c R ∧ ∃ a b,
          GhPackedRow w f g c i a ∧ GhPackedRow w f g c j b ∧
            Kh_truth_d E HC (if side then hc_name_edge else .neg hc_name_edge)
              (fun k => [a,b,w,f,g].get k) := by
  obtain ⟨η,c,Q,G,Q',G',oη,cc,prod,gs,new,gs',oc,oq',og'⟩ :=
    gh_hod_packed_pair_coordinates Z hw oδ pP
  obtain ⟨S,st,os,law⟩ := gh_hc_packed_pair_od_section Z side hw oδ pP prod fs gs tree idx iw jw
    of og ot real trans cover wH fH gH present
  obtain ⟨U,ut,ou,proj⟩ := od_hc_ordinal_relabel Z hw prod new gs gs' st cc oc oq' og' os
  exact ⟨η,Q',G',U,oη,new,gs',ut,ou,fun c => (proj c).trans (law c)⟩

#print axioms gh_hc_packed_pair_ordinal_section

end UltimateL.Intro.RankMarker
