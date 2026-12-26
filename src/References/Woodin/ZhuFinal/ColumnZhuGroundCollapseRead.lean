import ColumnZhuEvalRelationVote
import YesMetaZFC.Model.SetTheory.Internal.Collapse

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2800000

/-- Literal bounded formula transfer from any actual captured parameter
tuple through the true transitive collapse of the original hull. -/
theorem zhu_ground_collapse_delta
    {w H c R X d T B F : M.Domain}
    (hw : M.IsOmega w) (tr : M.TransitiveSet H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X T) (elem : Selem_d I w c d)
    (bt : M.TransitiveSet B) (iso : Mc_iso_d X B F)
    {n : Nat} (φ : Formula 1 n) (cl : φ.FreeClosed) (db : φ.IsDelta0)
    (ρ η : Env M n)
    (pin : ∀ i,Rd_entry_d (ρ.bound i) (η.bound i) F)
    (hn : Nonempty {x // M.mem x X}) :
    Formula.satisfies ρ φ↔Formula.satisfies η φ := by
  let hm := smem_sub_l I model sub
  obtain ⟨e,S,j,hB,hmap,_,_,_⟩ := mc_smaps_l Z hw iso hm
  let L := smdl_structure_l I (R:=T) hm.1.2.1
  let U := smdl_structure_l I (R:=S) hB.1.2.1
  let ξ : Env L n := ⟨fun i=>⟨ρ.bound i,(iso.function.bound_l (pin i)).1⟩,fun _=>Classical.choice L.nonempty⟩
  let ζ : Env U n := ⟨fun i=>⟨η.bound i,(iso.function.bound_l (pin i)).2⟩,fun _=>Classical.choice U.nonempty⟩
  let ξ' : Env (rt_model_l X hn) n := ⟨ξ.bound,ξ.free⟩
  have left : Formula.satisfies ξ φ↔Formula.satisfies ρ φ :=
    (smem_formula_l I hm hn φ ξ').symm.trans
      ((zhu_hull_delta_read CM hw tr model sub elem hn φ cl db ξ').trans
        (Formula.closed_env_l _ cl rfl))
  have right : Formula.satisfies ζ φ↔Formula.satisfies η φ :=
    (smem_delta_image_l I hB bt db ζ).trans (Formula.closed_env_l _ cl rfl)
  exact left.symm.trans ((smap_source_l I Z hw hm.1 hB.1 hmap φ cl ξ ζ pin).trans right)

include CM in
theorem zhu_ground_natural_fixed
    {w X F a b : M.Domain}
    (hw : M.IsOmega w) (inside : M.MemberSubset w X)
    (value : ∀ x y,Rd_entry_d x y F ↔ M.mem x X∧Mc_value_d X x y)
    (aw : M.mem a w) (ab : Rd_entry_d a b F) : a=b :=
  mc_fixed_transitive_l (ZF.models_kpi_l Z) (hw.isOrdinal (ZF.modelsKP Z)).1 inside aw ((value a b).mp ab).2

/-- The old actual decision table for any evaluated relation can be read
after collapse with the literal old finite ordinal labels unchanged. -/
theorem zhu_ground_vote_transfer
    {w χ H c R X d T B F G y A : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (above : M.mem w χ)
    (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X T) (elem : Selem_d I w c d)
    (wX : M.mem w X) (bt : M.TransitiveSet B) (iso : Mc_iso_d X B F)
    (value : ∀ x y,Rd_entry_d x y F ↔ M.mem x X∧Mc_value_d X x y)
    (gsub : M.MemberSubset G X) (AX : M.mem A X)
    (vote : ∀ i j p,M.mem i w→M.mem j w→KPair_d M p i j→
      (Rd_entry_d i j y↔∃ b,M.mem b G∧Rd_entry_d p b A)) :
    ∃ A0 K0,M.mem A0 B∧
      (∀ b0,M.mem b0 K0↔∃ b,M.mem b G∧Rd_entry_d b b0 F)∧
      ∀ i j p,M.mem i w→M.mem j w→KPair_d M p i j→
        (Rd_entry_d i j y↔∃ b0,M.mem b0 K0∧Rd_entry_d p b0 A0) := by
  obtain ⟨A0,aB,aa⟩ := iso.function.2.1 A AX
  obtainₛ K0,kr := ⟪b0 ∈ B | ∃ b ∈ G,rd_entry0_sat_l(b,b0,F)⟫
  have rr b0 : M.mem b0 K0↔∃ b,M.mem b G∧Rd_entry_d b b0 F :=
    (kr b0).trans ⟨And.right,fun h=>by obtain ⟨b,bg,bb⟩:=h;exact ⟨(iso.function.bound_l bb).2,b,bg,bb⟩⟩
  have inside : M.MemberSubset w X := fun i iw=>mh_natural_mem_l CM hw reg above hH model sub elem iw
  let hn : Nonempty {x // M.mem x X} := ⟨⟨w,wX⟩⟩
  let tr := ZF.h_transitive_l I Z hH
  refine ⟨A0,K0,aB,rr,?_⟩
  intro i j p iw jw pp
  have iX := inside i iw
  have jX := inside j jw
  obtain ⟨i0,ib,ii⟩ := iso.function.2.1 i iX
  obtain ⟨j0,jb,jj⟩ := iso.function.2.1 j jX
  have ieq := zhu_ground_natural_fixed CM hw inside value iw ii
  have jeq := zhu_ground_natural_fixed CM hw inside value jw jj
  subst i0 j0
  obtain ⟨s,sX,sp⟩ := mh_pair_l CM hw reg above hH model sub elem iX iX
  obtain ⟨t,tX,tp⟩ := mh_pair_l CM hw reg above hH model sub elem iX jX
  obtain ⟨q,qX,qp⟩ := mh_pair_l CM hw reg above hH model sub elem sX tX
  have qpair : KPair_d M q i j := ⟨s,t,fun x=>(sp x).trans ⟨fun h=>h.elim id id,Or.inl⟩,tp,qp⟩
  have pq := kpair_unique_l M Z.1 qpair pp
  subst q
  obtain ⟨p0,pB,pf⟩ := iso.function.2.1 p qX
  let φ : Formula 1 3 := kpair0_m (.bound 0) (.bound 1) (.bound 2)
  let ρ : Env M 3 := ⟨fun k=>[p,i,j].get k,fun _=>p⟩
  let η : Env M 3 := ⟨fun k=>[p0,i,j].get k,fun _=>p0⟩
  have eq := zhu_ground_collapse_delta CM hw tr model sub elem bt iso φ
    (kpair0_m_freeClosed _ _ _ rfl rfl rfl) (kpair0_delta_l ..) ρ η
    (Fin.cases pf (Fin.cases ii (Fin.cases jj (fun k=>Fin.elim0 k)))) hn
  have pp0 := (kpair0_sat_l Z.1 η (.bound (0:Fin 3)) (.bound 1) (.bound 2)).mp
    (eq.mp ((kpair0_sat_l Z.1 ρ (.bound (0:Fin 3)) (.bound 1) (.bound 2)).mpr pp))
  have peq := kpair_unique_l M Z.1 pp0 pp
  change p0 = p at peq
  subst p0
  have entry b b0 (bb : Rd_entry_d b b0 F) : Rd_entry_d p b A↔Rd_entry_d p b0 A0 := by
    let φ : Formula 1 3 := rd_entry0_m (.bound 0) (.bound 1) (.bound 2)
    let ρ : Env M 3 := ⟨fun k=>[p,b,A].get k,fun _=>p⟩
    let η : Env M 3 := ⟨fun k=>[p,b0,A0].get k,fun _=>p⟩
    exact ((rd_entry0_sat_l Z.1 ρ (.bound (0:Fin 3)) (.bound 1) (.bound 2)).symm.trans
      ((zhu_ground_collapse_delta CM hw tr model sub elem bt iso φ
        (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl) (rd_entry0_delta_l ..) ρ η
        (Fin.cases pf (Fin.cases bb (Fin.cases aa (fun k=>Fin.elim0 k)))) hn).trans
        (rd_entry0_sat_l Z.1 η (.bound (0:Fin 3)) (.bound 1) (.bound 2))))
  rw [vote i j p iw jw pp]
  constructor
  · rintro ⟨b,bg,h⟩
    obtain ⟨b0,_,bb⟩ := iso.function.2.1 b (gsub _ bg)
    exact ⟨b0,(rr b0).mpr ⟨b,bg,bb⟩,(entry b b0 bb).mp h⟩
  · rintro ⟨b0,bk,h⟩
    obtain ⟨b,bg,bb⟩ := (rr b0).mp bk
    exact ⟨b,bg,(entry b b0 bb).mpr h⟩

#print axioms zhu_ground_collapse_delta
#print axioms zhu_ground_natural_fixed
#print axioms zhu_ground_vote_transfer
end UltimateL.RouteCol
