import UltimateL_WoodinHCAtomicFibre
import UltimateL_WoodinHODProjection
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionIntersection

/-! The consequent of raw congruence quantifies over a *single* name o
in both a ∈ o and b ∉ o. Intersect the two signed fibres inside HOD.
The intersection theorem preserves the common input on all outer reals,
which allows the failure witness to descend by a rank argument. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative
open Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "J" => kp_pair_l (ZF.modelsKP W)

private def ghHodIn : FullMap H M :=
  ⟨Subtype.val,fun _ _ h => Subtype.ext h,fun b y =>
    ⟨fun h => ⟨⟨y,hod_transitive_l b.property h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩

private theorem gh_inner_fibre {u : H.Domain} {κ Q F T : M.Domain}
    (hu : H.IsOmega u) (ok : M.IsOrdinal κ) (prod : M.IsCartesianProduct I Q u.val κ)
    (fs : Fseq_space_d I u.val Q F) (tree : Tree_d (M := M) F T) (od : Od_d (M := M) T) :
    ∃ k q f t : H.Domain, H.IsCartesianProduct J q u k ∧
      Fseq_space_d J u q f ∧ Tree_d (M := H) f t ∧ q.val = Q ∧ f.val = F ∧ t.val = T := by
  let e := ghHodIn Z
  have hw := image_omega_kp_l e.map e.inj e.full W (ZF.modelsKP Z) hu
  let k : H.Domain := ⟨κ,hod_ordinal_l Z ok⟩
  obtain ⟨q,qp⟩ := ZF.exists_cartesianProduct W J u k
  have qp' : M.IsCartesianProduct I q.val u.val κ := image_product_l e.map e.inj e.full qp
  obtain rfl : q.val = Q := Z.1.eq_of_same_members _ _ (fun t => (qp' t).trans (prod t).symm)
  obtain ⟨f,gs⟩ := ZF.fseq_space_exists_l J W hu q
  have gs' := image_fseq_l W Z e.map e.inj e.full hu hw gs
  obtain rfl : f.val = F := Z.1.eq_of_same_members _ _ (fun t => (gs' t).trans (fs t).symm)
  let t : H.Domain := ⟨T,hod_of_od_members Z od
    (fun p hp => hod_transitive_l f.property (tree.1 p hp))⟩
  refine ⟨k,q,f,t,qp,gs,?_,rfl,rfl,rfl⟩
  let ρ : Env H 3 := ⟨fun i => [u,q,t].get i, fun _ => t⟩
  exact (mh_tree_iff_l W hu gs).mp
    ((mh_tree_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2)).mp
      ((delta0_image_l e.map e.inj e.full (mh_tree_delta_l ..) ρ).mpr
        ((mh_tree_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2)).mpr
          ((mh_tree_iff_l Z hw fs).mpr tree))))

private theorem gh_shared_fibre_witness {w κ Q F T ν P G S : M.Domain}
    (hw : M.IsOmega w)
    (ok : M.IsOrdinal κ) (prod : M.IsCartesianProduct I Q w κ)
    (fs : Fseq_space_d I w Q F) (tree : Tree_d (M := M) F T) (od : Od_d (M := M) T)
    (ol : M.IsOrdinal ν) (prod' : M.IsCartesianProduct I P w ν)
    (gs : Fseq_space_d I w P G) (tree' : Tree_d (M := M) G S) (od' : Od_d (M := M) S)
    (ex : ∃ o, Tp_projection_d I w w Q F T o ∧ Tp_projection_d I w w P G S o) :
    ∃ o, Hod_d (M := M) o ∧ Tp_projection_d I w w Q F T o ∧ Tp_projection_d I w w P G S o := by
  let e := ghHodIn Z
  obtain ⟨u,hu⟩ := ZF.exists_omega W
  have hw' := image_omega_kp_l e.map e.inj e.full W (ZF.modelsKP Z) hu
  obtain rfl : u.val = w := hw'.eq_l Z.1 hw
  obtain ⟨_,q,f,t,qp,fx,tx,rfl,rfl,rfl⟩ := gh_inner_fibre Z hu ok prod fs tree od
  obtain ⟨_,p,g,s,pp,gx,sx,rfl,rfl,rfl⟩ := gh_inner_fibre Z hu ol prod' gs tree' od'
  obtain ⟨_,l,h,r,lp,hx,rx,_,up⟩ := tp_projection_inter_l W hu qp pp fx gx tx sx
  have both := up M Z e.map e.inj e.full hw'
  have hs := image_fseq_l W Z e.map e.inj e.full hu hw' hx
  have rt := image_tree_l e.map e.inj e.full rx
  obtain ⟨o,ho⟩ := ex
  obtain ⟨y,fy,br,_⟩ := (both o).mpr ho
  have inside : ∃ z, H.IsSetFunctionFromTo J z u l ∧ Branch_d (M := H) h r z := by
    apply Classical.byContradiction
    intro no
    obtain ⟨a,b,rk⟩ := tree_rank_l W hu (ZFC.dc_l J (hod_zfc Z) hu) hx rx
      (fun v fv bv => no ⟨v,fv,bv⟩)
    let η : Env H 5 := ⟨fun i => [u,l,r,a,b].get i,fun _ => u⟩
    have rank : Cg_rank_d (M := M) u.val l.val r.val a.val b.val :=
      (cg_rank0_sat_l (ZF.modelsKP Z) (image_env_l e.map η) (.bound 0) (.bound 1) (.bound 2)
        (.bound 3) (.bound 4)).mp
      ((delta0_image_l e.map e.inj e.full (cg_rank0_delta_l ..) η).mp
        ((cg_rank0_sat_l (ZF.modelsKP W) η (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mpr rk))
    exact Cg_rank_d.no_branch_l Z hw' hs rt rank fy br
  obtain ⟨z,fz,bz⟩ := inside
  obtain ⟨d,left⟩ := tp_left_l J W lp
  obtain ⟨v,_,recode⟩ := ZF.fseq_compose_l J W left.1 fz
  have small : Tp_projection_d J u u l h r v := ⟨z,fz,bz,(left.projection_l J W fz).mp recode⟩
  exact ⟨v.val,v.property,(both v.val).mp
    ((projection_trace_of_inner_tree W Z e hu (ZFC.dc_l J (hod_zfc Z) hu) hx hs rx).mp small)⟩

/-- For the two actual signed presentations of the membership column,
failure of the substitution clause in `gh_raw_congr_m` has one HOD
counterexample. The two ordinal heights may differ. -/
theorem gh_shared_congr_counterexample (p : GhNameQueryData Z)
    {κ Q F T ν P G S a b : M.Domain}
    (ok : M.IsOrdinal κ) (prod : M.IsCartesianProduct I Q p.ω κ)
    (fs : Fseq_space_d I p.ω Q F) (tree : Tree_d (M := M) F T) (od : Od_d (M := M) T)
    (ol : M.IsOrdinal ν) (prod' : M.IsCartesianProduct I P p.ω ν)
    (gs : Fseq_space_d I p.ω P G) (tree' : Tree_d (M := M) G S) (od' : Od_d (M := M) S)
    (idx : Kc_index_d I p.ω p.f p.g) (of : Od_d (M := M) p.f) (og : Od_d (M := M) p.g)
    (pos : ∀ c, Fn0_d p.ω p.ω c → (Tp_projection_d I p.ω p.ω Q F T c ↔ M.mem c p.E))
    (neg : ∀ c, Fn0_d p.ω p.ω c → (Tp_projection_d I p.ω p.ω P G S c ↔ ¬ M.mem c p.E))
    (ar : M.mem a p.R) (br : M.mem b p.R) (oa : Od_d (M := M) a) (ob : Od_d (M := M) b)
    (bad : ∃ o, M.mem o p.R ∧ Rd_entry_d a o p.P ∧ ¬ Rd_entry_d b o p.P) :
    ∃ o, Hod_d (M := M) o ∧ M.mem o p.R ∧ Rd_entry_d a o p.P ∧ ¬ Rd_entry_d b o p.P := by
  have hw := p.real.1
  obtain ⟨U,tu,ou,left⟩ := gh_hc_atomic_od_fibre Z (E := p.E) true hw ok prod fs tree idx
    (fn0_of_function_l (ZF.modelsKP Z) ((p.real.2 a).mp ar)) oa of og od p.real
    p.trans p.cover p.wH p.fH p.gH pos
  obtain ⟨V,tv,ov,right⟩ := gh_hc_atomic_od_fibre Z (E := p.E) false hw ol prod' gs tree' idx
    (fn0_of_function_l (ZF.modelsKP Z) ((p.real.2 b).mp br)) ob of og od' p.real
    p.trans p.cover p.wH p.fH p.gH neg
  have edge := hc_name_edge_truth Z p.trans p.real p.cover p.wH p.fH p.gH p.read
  obtain ⟨o,or',ao,bo⟩ := bad
  have lo := (left o).mpr ⟨or',(edge a o ar or').mpr ao⟩
  have ro := (right o).mpr ⟨or',(not_congr (edge b o br or')).mpr bo⟩
  obtain ⟨v,hv,lv,rv⟩ := gh_shared_fibre_witness Z hw ok prod fs tu ou ol prod' gs tv ov
    ⟨o,lo,ro⟩
  obtain ⟨vr,av⟩ := (left v).mp lv
  exact ⟨v,hv,vr,(edge a v ar vr).mp av,(not_congr (edge b v br vr)).mp ((right v).mp rv).2⟩

#print axioms gh_shared_congr_counterexample

end UltimateL.Intro.RankMarker
