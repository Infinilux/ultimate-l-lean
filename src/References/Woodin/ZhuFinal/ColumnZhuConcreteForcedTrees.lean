import ColumnZhuQuerySound
import ColumnZhuQueryForceSyntax
import UltimateL_TreeComplement
import ColumnZhuQueryBit
import UltimateL_SteelRecodedComplement
import YesMetaZFC.SetTheory.InaccessibleHierarchy
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.RouteCol
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 6000000
theorem vp_concrete_query_forced_trees {ω χ α₀ X c R V f T θ Uθ : M.Domain}
    (hw : M.IsOmega ω) (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (cert : Zc_model_d I ω c X R) (wx : M.mem ω X) (χx : M.mem χ X) (ax : M.mem α₀ X)
    (above : M.mem ω χ) (reg : M.IsRegularCardinal I χ) (str : M.IsStrongLimitCardinal I χ)
    (rV : V_d I χ V) (sub : M.MemberSubset V X) (vX : M.mem V X)
    (wθ : M.mem ω θ) (regθ : M.IsRegularCardinal I θ) (strθ : M.IsStrongLimitCardinal I θ) (rθ : V_d I θ Uθ) (xθ : M.mem X Uθ)
    (fseq : Fseq_space_d I ω X T) (fn : M.IsSetFunctionFromTo I f T X)
    (p q σ : (smdl_structure_l I (R := R) src.1.2.1).Domain)
    (pV : M.mem p.val V) (qV : M.mem q.val V) (O : Cond_order_d M p.val q.val p.val)
    (empty:∀ v,¬M.mem v σ.val)
    (valid:∃ b,M.mem b p.val∧b≠p.val)
    (A : M.Domain → Prop)
    (cnt : ∃ e : Nat → M.Domain,Function.Surjective e)
    (good : VpQueryGoodHull CM zhuQueryFormula src ⟨ω,wx⟩ p q σ ⟨α₀,ax⟩ cert hw χ V f A) :

    ∃ μ Y F positive negative, M.mem μ θ ∧ M.IsOrdinal μ ∧
      M.IsCartesianProduct I Y ω μ ∧ Fseq_space_d I ω Y F ∧
      Tree_d F positive ∧ Tree_d F negative ∧
      M.mem μ Uθ ∧ M.mem Y Uθ ∧ M.mem F Uθ ∧ M.mem positive Uθ ∧ M.mem negative Uθ ∧
      (∀ x, Fn0_d ω ω x →
        (Tp_projection_d I ω ω Y F positive x ↔ A x)∧
        (Tp_projection_d I ω ω Y F negative x ↔ ¬A x))∧
      QComplements (M:=M) p.val q.val ω Y F positive negative ∧
      ∀ {G : M.Domain → Prop} (gen : Generic_d M p.val q.val p.val G),
        let W := extension_l M Z p.val q.val p.val G
        let ZW := preserves_zf_l O Z gen
        let J := kp_pair_l (ZF.modelsKP ZW)
        ∃ j : M.Domain → W.Domain, (∀ a, Gval_d M p.val q.val p.val G a (j a)) ∧
          (let native := ZFC.models_zf_l (cert.native_l I Z hw)
           let U := extension_l (smdl_structure_l I (R := R) src.1.2.1) native p q p (G ∘ Subtype.val)
           ∀ x : W.Domain, Fn0_d (j ω) (j ω) x →
             ∃ τ : (smdl_structure_l I (R := R) src.1.2.1).Domain,
             ∃ k : (smdl_structure_l I (R := R) src.1.2.1).Domain → U.Domain,
             ∃ y z : U.Domain,
              (∀ v, Gval_d _ p q p (G ∘ Subtype.val) v (k v)) ∧
              Fn_value_d native (j ∘ Subtype.val) p q p ⟨ω,wx⟩ τ (G ∘ Subtype.val) x ∧
              Qval_d _ p q p (G ∘ Subtype.val) σ z ∧
              Qval_d _ p q p (G ∘ Subtype.val) τ y ∧
              (let ρ : Env U 4 := ⟨fun i => [z,k ⟨ω,wx⟩,k ⟨α₀,ax⟩,y].get i,fun _ => z⟩;
                (Formula.satisfies ρ zhuQueryFormula ↔ Tp_projection_d J (j ω) (j ω) (j Y) (j F) (j positive) x) ∧
                (¬ Formula.satisfies ρ zhuQueryFormula ↔ Tp_projection_d J (j ω) (j ω) (j Y) (j F) (j negative) x))) ∧
          (∀ x : W.Domain, Tp_projection_d J (j ω) (j ω) (j Y) (j F) (j positive) x →
            ¬ Tp_projection_d J (j ω) (j ω) (j Y) (j F) (j negative) x) := by
  let N := smdl_structure_l I (R := R) src.1.2.1
  let native := ZFC.models_zf_l (cert.native_l I Z hw)
  let w : N.Domain := ⟨ω,wx⟩
  let a : N.Domain := ⟨α₀,ax⟩
  have ni : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ e => Subtype.ext e
  have nf := smem_full_l I src tr
  have O₀ : Cond_order_d N p q p := image_cond_order_reflect_l (ZF.modelsKP native) Z.1 Subtype.val ni nf O
  have name := name_empty_l N (KP.exists_pair (ZF.modelsKP native)) p σ
    (fun v h=>empty v.val ((image_member_l Subtype.val ni nf).mpr h))
  obtain_dep ⟨u,C,S,L,E,K,ssk⟩ := ssk_exists_l I CM hw c src.1.2.1
  have eq : T = S := Z.1.eq_of_same_members T S (fun x => (fseq x).trans (ssk.params x).symm)
  obtain_dep ⟨K',label,ssk',tL,op⟩ := ssk.reserve_l CM hw src.1 (eq ▸ fn)
  obtain_dep ⟨Wₛ,D₀,J₀,Ys,ds,hs,Fs,As,sh⟩ := ssk'.tree_l Z hw src.1
  obtain_dep ⟨Zg,Yg,dg,hg,lg,rg,Fg,Ag,gn⟩ := gn_tree_exists_l Z hw X p.val q.val
  obtain_dep ⟨B,fb,read⟩ := ZF.exists_constantFunction Z I (source := ω) χx
  obtain_dep ⟨C₀,params,vC,σC,aC,register,Z₀,W,Y₀,b,d,e,h,l,r,F₀,A₀,joint,
    de,df,Zn,Wn,H,an,bn,cn,dn,ln,rn,Y,dx,dh,F,An,link,positive,negative,pos,neg⟩ :=
    qs_context_l Z (φ := vpQuerySign zhuQueryFormula) (vpQuerySign_closed zhuQueryFormula zhuQueryFormula_closed) hw sh gn p.property q.property vX σ.property ax
      (fn0_of_function_l (ZF.modelsKP Z) fb)
  obtain_dep ⟨o,_,ow⟩ := hw.1.1
  have χC := register o χ ((read o χ).mpr ⟨ow,rfl⟩)
  have sound (s : Bool) (U : M.Domain) (tree : Qs_tree_d Z (vpQuerySign zhuQueryFormula s) link.tree σ.val a.val U) (x : M.Domain)
      (hx : Tp_projection_d I ω ω Y F U x) :=
    vp_query_tree_sound CM zhuQueryFormula_closed src tr w p q σ a cert hw O₀ sh gn joint link tree params χC vC σC aC tL op A good hx
  have hp := sound true positive pos
  have hn := sound false negative neg
  have disjoint x (hx : Tp_projection_d I ω ω Y F positive x) (hy : Tp_projection_d I ω ω Y F negative x) : False :=
    (hn x hy) (hp x hx)
  let pair := link.tree.letters.product
  let space := link.tree.sequences
  have hered := ZFC.inaccessible_hereditary_l I CM hw above reg str rV
  let ρ : Env M 62 := ⟨fun i => [ω,c,X,R,χ,V,p.val,q.val,σ.val,α₀,u,C,S,L,E,K',Wₛ,D₀,J₀,Ys,ds,hs,Fs,As,
    Zg,Yg,dg,hg,lg,rg,Fg,Ag,C₀,Z₀,W,Y₀,b,d,e,h,l,r,F₀,A₀,de,df,Zn,Wn,H,an,bn,cn,dn,ln,rn,Y,dx,dh,F,An,
    positive,negative].get i,fun _=>ω⟩
  have data : Formula.satisfies ρ zhu_tree_input_m := by
    apply (zhu_tree_input_sat_l Z (vpQuerySign_closed zhuQueryFormula zhuQueryFormula_closed true) ρ).mpr
    refine_pack ⟨hw,src,tr,cert,wx,ax,empty,σ.property,above,reg,hered,sub,pV,qV,O,valid,sh,gn,joint,link.tree,
      link.projections,params,?_,?_⟩
    · apply (@qs_tree_shape_l M (vpQuerySign zhuQueryFormula true) (vpQuerySign_closed zhuQueryFormula zhuQueryFormula_closed true) Z _ ρ
        (.bound 2) (.bound 6) (.bound 7) (.bound 8) (.bound 0) (.bound 9) (.bound 55) (.bound 44) (.bound 45)
        (.bound 49) (.bound 50) (.bound 51) (.bound 52) (.bound 53) (.bound 54) (.bound 56) (.bound 57) (.bound 58)
        (.bound 59) (.bound 60)).mp
      exact (qs_tree_sat_l Z (vpQuerySign_closed zhuQueryFormula zhuQueryFormula_closed true) ρ (.bound 2) (.bound 6) (.bound 7) (.bound 8) (.bound 0) (.bound 9)
        (.bound 55) (.bound 44) (.bound 45) (.bound 49) (.bound 50) (.bound 51) (.bound 52) (.bound 53) (.bound 54)
        (.bound 56) (.bound 57) (.bound 58) (.bound 59) (.bound 60) link.tree).mpr pos
    · apply (@qs_tree_shape_l M (vpQuerySign zhuQueryFormula false) (vpQuerySign_closed zhuQueryFormula zhuQueryFormula_closed false) Z _ ρ
        (.bound 2) (.bound 6) (.bound 7) (.bound 8) (.bound 0) (.bound 9) (.bound 55) (.bound 44) (.bound 45)
        (.bound 49) (.bound 50) (.bound 51) (.bound 52) (.bound 53) (.bound 54) (.bound 56) (.bound 57) (.bound 58)
        (.bound 59) (.bound 61)).mp
      exact (qs_tree_sat_l Z (vpQuerySign_closed zhuQueryFormula zhuQueryFormula_closed false) ρ (.bound 2) (.bound 6) (.bound 7) (.bound 8) (.bound 0) (.bound 9)
        (.bound 55) (.bound 44) (.bound 45) (.bound 49) (.bound 50) (.bound 51) (.bound 52) (.bound 53) (.bound 54)
        (.bound 56) (.bound 57) (.bound 58) (.bound 59) (.bound 61) link.tree).mpr neg
  have base := (zhu_tree_cover_sat_l Z ρ).mp (zhu_tree_cover_reflect_l CM ρ data)
  have outer := v_transitive_l I rθ
  have wθ' := outer X xθ ω wx
  have pθ := outer X xθ p.val p.property
  have prod {A B C : M.Domain} := ZF.v_product_mem_l I Z (A := A) (B := B) (P := C) rθ regθ.isLimitOrdinal
  have ysθ := prod xθ wθ' sh.letters
  have zgθ := prod pθ wθ' gn.inner
  have ygθ := prod xθ zgθ gn.outer
  have zθ := prod ysθ ygθ joint.letters.pair₁
  have w₂θ := prod wθ' wθ' joint.letters.pair₂
  have jθ := prod zθ w₂θ joint.letters.pair₃
  have znθ := prod jθ wθ' link.tree.letters.auxiliary.pair₁
  have wnθ := prod wθ' wθ' link.tree.letters.auxiliary.pair₂
  have hθ := prod znθ wnθ link.tree.letters.auxiliary.pair₃
  obtain_dep ⟨μ,μθ,ι,inj⟩ := ZFC.inaccessible_member_small_l CM hw wθ regθ strθ rθ hθ
  have μU := ZF.v_ordinal_mem_l I Z rθ μθ
  obtain ⟨Y',pair'⟩ := ZF.exists_cartesianProduct Z I ω μ
  obtain ⟨F',space'⟩ := ZF.fseq_space_exists_l I Z hw Y'
  have yU := prod wθ' μU pair'
  have fU := ZF.v_fseq_mem_l I Z rθ regθ.isLimitOrdinal hw wθ' yU space'
  obtain ⟨i,code⟩ := exists_coord_inj Z pair pair' inj
  obtain ⟨T',tr',nodes,same⟩ := recode_tree_of_inj Z hw code space space' pos.tree
  obtain ⟨S',sr',nodes',same'⟩ := recode_tree_of_inj Z hw code space space' neg.tree
  refine_pack ⟨μ,Y',F',T',S',μθ,regθ.isCardinal.1.mem μθ,pair',space',tr',sr',μU,yU,fU,
    v_subset_mem_l I rθ fU tr'.1,v_subset_mem_l I rθ fU sr'.1,
    ?_,?_,?_⟩
  · intro x fx
    rcases base x fx with h|h
    · exact ⟨(same x).trans ⟨hp x,fun _=>h⟩,(same' x).trans ⟨hn x,fun no=>(no (hp x h)).elim⟩⟩
    · exact ⟨(same x).trans ⟨hp x,fun yes=>((hn x h) yes).elim⟩,(same' x).trans ⟨hn x,fun _=>h⟩⟩
  · apply (qComplements_iff p.val q.val ω Y' F' T' S').mpr
    intro b hb _
    let fields : Fin 5 → M.Domain := fun n=>[ω,Y',F',T',S'].get n
    obtain ⟨τ,ck⟩:=Classical.axiomOfChoice (fun n=>(zf_check_l M Z hb (fields n)).imp fun _ h=>h.1)
    have names n:=check_name_l M (check_range_l M Z) hb (ck n)
    refine ⟨τ,ck,forces_countable CM O cnt complement_m complement_m_freeClosed τ names hb ?_⟩
    intro G gen gb ξ values
    let ZW:=preserves_zf_l O Z gen
    obtain ⟨j,checks,jf,ji⟩:=check_map_l O Z gen gb
    let em:FullMap M (extension_l M Z p.val q.val p.val G):=⟨j,ji,jf⟩
    have ground x:=(gval_check_map_l O Z gen gb j checks x (j x)).mpr rfl
    have cover:=vp_query_signed_extension_cover_l CM zhuQueryFormula_closed src tr w p q σ a hw cert reg above hered sub pV O₀ name sh gn
      joint link params pos neg gen j ground
    have hw' := image_omega_l (hEN:=ZW.1) j ji jf Z (internal_foundation_l O Z gen) hw
      (fun D=>KP.difference_exists_d (ZF.modelsKP ZW) D (j ω))
    have dc:=ZFC.dc_l I CM hw
    have disj:=tp_disjoint_image_l Z ZW j ji jf hw hw' dc pair pair space space pos.tree neg.tree disjoint
    have pI:=recode_projection_image Z ZW em hw code space space' pos.tree nodes
    have nI:=recode_projection_image Z ZW em hw code space space' neg.tree nodes'
    have same n:ξ.bound n=j (fields n):=qval_unique_l (values n) (checks _ _ (ck n))
    have eq:ξ.bound=fun n=>[j ω,j Y',j F',j T',j S'].get n :=
      funext (Fin.cases (same 0) (Fin.cases (same 1) (Fin.cases (same 2) (Fin.cases (same 3) (Fin.cases (same 4) (fun n=>n.elim0))))))
    apply (complement_sat_l ZW ξ).mpr
    change Complement ZW ξ.bound
    rw [eq]
    intro x fx
    refine ⟨fun pos neg=>disj x ((pI x).mp pos) ((nI x).mp neg),?_⟩
    intro hn
    rcases cover x fx with h|h
    · exact (pI x).mpr h
    · exact (hn ((nI x).mpr h)).elim
  · intro G gen
    obtain_dep ⟨b,hb⟩ := gen.inhabited
    obtain_dep ⟨j,jc,jf,ji⟩ := check_map_l O Z gen hb
    have ground x := (gval_check_map_l O Z gen hb j jc x (j x)).mpr rfl
    let W := extension_l M Z p.val q.val p.val G
    let ZW := preserves_zf_l O Z gen
    have hw' := image_omega_l (hEN := ZW.1) j ji jf Z (internal_foundation_l O Z gen) hw
      (fun D => KP.difference_exists_d (ZF.modelsKP ZW) D (j ω))
    have cover := vp_query_signed_extension_bit_l CM zhuQueryFormula_closed src tr w p q σ a hw cert reg above hered sub pV O₀ name sh gn
      joint link params pos neg gen j ground
    have dc := ZFC.dc_l I CM hw
    have disj := tp_disjoint_image_l Z ZW j ji jf hw hw' dc pair pair space space pos.tree neg.tree disjoint
    let em : FullMap M W := ⟨j,ji,jf⟩
    have posImage := recode_projection_image Z ZW em hw code space space' pos.tree nodes
    have negImage := recode_projection_image Z ZW em hw code space space' neg.tree nodes'
    refine ⟨j,ground,?_,fun x hp hn=>disj x ((posImage x).mp hp) ((negImage x).mp hn)⟩
    dsimp only
    intro x rx
    obtain_dep ⟨τ,k,y,z,kg,named,zv,yv,yes,no⟩ := cover x rx
    exact ⟨τ,k,y,z,kg,named,zv,yv,⟨fun h=>(posImage x).mpr (yes h),fun pos=>Classical.byContradiction fun h=>disj x ((posImage x).mp pos) (no h)⟩,
      ⟨fun h=>(negImage x).mpr (no h),fun neg h=>disj x (yes h) ((negImage x).mp neg)⟩⟩
  
  
#print axioms vp_concrete_query_forced_trees
end YesMetaZFC.SetTheory.Stationary
