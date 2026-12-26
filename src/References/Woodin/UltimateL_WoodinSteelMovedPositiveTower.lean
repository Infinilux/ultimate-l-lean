import UltimateL_WoodinSteelStrengthJointTower
import UltimateL_WoodinReflectingMeasures

/-! The positive branch tower and its actual pointwise copy at a Woodin
window. Joint completeness is first reflected into the source rank and
then carried using that very window's elementary map and countable
closure in the ambient ground. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
private theorem graph_in_rank {δ X D Y f : M.Domain} (rank : V_d I δ X) (lim : M.IsLimitOrdinal δ)
    (hd : M.mem D X) (hy : M.mem Y X) (ff : Fn0_d D Y f) : M.mem f X := by
  obtain ⟨B,bX,dB,yB⟩ := v_joint_bound_l I rank hd hy
  exact v_relation_mem_l I rank lim bX (fun p hp => by
    obtain ⟨d,dd,y,yy,pr⟩ := ff.1 p hp
    exact ⟨d,dB _ dd,y,yB _ yy,pr⟩)

include Z in
private theorem rank_source_complete {δ X : M.Domain} (rank : V_d I δ X) (lim : M.IsLimitOrdinal δ)
    (ne : Nonempty {a // M.mem a X}) (w P T : (rt_model_l X ne).Domain)
    (cc : Rq_thread_complete_d w.val P.val T.val) : Rq_thread_complete_d w P T := by
  let tr := v_transitive_l I rank
  let S := rt_model_l X ne
  let e : FullMap S M := ⟨Subtype.val,fun _ _ eq => Subtype.ext eq,
    fun a y => ⟨fun h => ⟨⟨y,tr a.val a.property y h⟩,h,rfl⟩,fun ⟨_,hy,eq⟩ => eq ▸ hy⟩⟩
  intro C A fa large
  have fa₀ := (rt_fn_l tr ne Z.1 w C A).mp fa
  have tests : Rq_thread_large_d T.val A.val := by
    intro n a na
    have nX := tr w.val w.property n (fa₀.bound_l na).1
    have aX := tr C.val C.property a (fa₀.bound_l na).2
    obtain ⟨u,nu,au⟩ := large ⟨n,nX⟩ ⟨a,aX⟩ ((rt_entry_l tr ne Z.1 _ _ A).mpr na)
    exact ⟨u.val,(rt_entry_l tr ne Z.1 _ _ T).mp nu,au⟩
  obtain ⟨f,ff,path⟩ := cc C.val A.val fa₀ tests
  let f' : S.Domain := ⟨f,graph_in_rank Z rank lim w.property P.property ff⟩
  refine ⟨f',(rt_fn_l tr ne Z.1 w P f').mpr ff,?_⟩
  intro n a na
  obtain ⟨v,va,fv,vf⟩ := path n.val a.val ((rt_entry_l tr ne Z.1 n a A).mp na)
  let v' : S.Domain := ⟨v,tr a.val a.property v va⟩
  exact ⟨v',va,(rt_fn_l tr ne Z.1 n P v').mpr fv,fun _ h => vf _ h⟩

include Z in
/-- The selected tower graph in the ambient ground has one jointly
complete image along the actual rank embedding. This proves the positive
ground-tower transport even though the image rows are not ambient
ultrafilters. -/
theorem steel_window_moves_complete_tower {w δ κ L X R A V Y S B i κ' U T : M.Domain}
    (hw : M.IsOmega w) (rank : V_d I δ X) (lim : M.IsLimitOrdinal δ)
    (strong : Wd_closed_strength_d Z w κ L X R A V Y S B i κ') (uX : M.mem U X)
    (ft : Fn0_d w U T) (cc : Rq_thread_complete_d w κ T) :
    ∃ T', Rd_entry_d T T' i ∧ Rq_thread_complete_d w κ' T' := by
  let tr := v_transitive_l I rank
  have wκ := ed_critical_omega_l I Z hw strong.embedding tr strong.transitive strong.critical
  have iw := strong.critical.fixed w wκ
  have ik := strong.critical.image
  obtain ⟨c,d,sm,dm,emb,source,target⟩ := strong.models
  have wX := emb.1.1.input_mem_of_pairMember iw
  have κX := emb.1.1.input_mem_of_pairMember ik
  let nx : Nonempty {a // M.mem a X} := ⟨⟨w,wX⟩⟩
  let ny : Nonempty {a // M.mem a Y} := ⟨⟨w,strong.omega_mem⟩⟩
  let C₀ := rt_model_l X nx
  let C₁ := rt_model_l Y ny
  let Z₀ := ZFC.models_zf_l (source.membership_l I Z hw sm nx)
  let Z₁ := ZFC.models_zf_l (target.membership_l I Z hw dm ny)
  let f (a : C₀.Domain) := Classical.choose (emb.1.1.2.2 a.val a.property)
  have row (a : C₀.Domain) := Classical.choose_spec (emb.1.1.2.2 a.val a.property)
  let j (a : C₀.Domain) : C₁.Domain := ⟨f a,(row a).1⟩
  have loc (a : C₀.Domain) : Rd_entry_d a.val (j a).val i := (row a).2
  have el : Elementary j := by
    intro n φ closed ξ
    let η := image_env_l j ξ
    exact (smem_formula_l I sm nx φ ξ).trans ((smap_source_l I Z hw sm.1 dm.1 emb φ closed
      ⟨ξ.bound,ξ.free⟩ ⟨η.bound,η.free⟩ (fun k => loc (ξ.bound k))).trans (smem_formula_l I dm ny φ η).symm)
  let Ω : C₀.Domain := ⟨w,wX⟩
  let P : C₀.Domain := ⟨κ,κX⟩
  let t : C₀.Domain := ⟨T,graph_in_rank Z rank lim wX uX ft⟩
  have src := rank_source_complete Z rank lim nx Ω P t cc
  have im := steel_elementary_joint_tower Z₀ Z₁ j el src
  have wo : j Ω = (⟨w,strong.omega_mem⟩ : C₁.Domain) := Subtype.ext (emb.1.1.1.2 _ _ _ (loc Ω) iw)
  have pk : (j P).val = κ' := emb.1.1.1.2 _ _ _ (loc P) ik
  have im' := wo ▸ im
  exact ⟨(j t).val,loc t,pk ▸ steel_strength_joint_tower Z hw strong (j P) (j t) im'⟩

#print axioms steel_window_moves_complete_tower
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
