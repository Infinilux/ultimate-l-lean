import UltimateL_WoodinGHSteelBranchAlphabet
import YesMetaZFC.Model.Forcing.Order.GlobalDense

/-! Select a common small pool of signed branch names before choosing
the tower generic. Non-real names are discharged on the same dense
domain, so no closure of the real-name family is assumed. -/
namespace UltimateL.Intro.WeakCollapse.ReflectingMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing
universe u
variable {M : Structure.{u}}

section Syntax
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate SteelSignedBranch / steelSignedBranch_m (w Y H T x β) in M using Z.1, I satisfies steelSignedBranch_sat_l :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(β,w,Y) ∧ Branch_d(H,T,β) ∧
    Formula.satisfies_isLeftFunctionProjection_iff(x,β,w,w)⟫

private noncomputable def steel_branch_body : Formula 1 6 :=
  steelSignedBranch_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)

private theorem steel_branch_closed : steel_branch_body.FreeClosed := by
  simp -implicitDefEqProofs [steel_branch_body, steelSignedBranch_m, Formula.isLeftFunctionProjection,
    Definitional.Formula.FreeClosed]

private noncomputable def steel_not_real : Formula 1 2 := .neg (fn0_m (.bound 0) (.bound 0) (.bound 1))
private theorem steel_not_real_closed : steel_not_real.FreeClosed :=
  fn0_m_freeClosed _ _ _ rfl rfl rfl

private noncomputable def steel_force_branch_m {n} (P U c d H T τ f a : Term n) : Formula 1 n :=
  force_at_m steel_branch_body (fun i => [c,d,H,T,τ,f].get i) P U P a

include Z in
private theorem steel_force_branch_sat_l {n} (ρ : Env M n) (P U c d H T τ f a : Term n) :
    Formula.satisfies ρ (steel_force_branch_m P U c d H T τ f a) ↔
      Forces_d M (P.eval ρ) (U.eval ρ) (P.eval ρ) steel_branch_body
        ⟨fun i => [(c.eval ρ),(d.eval ρ),(H.eval ρ),(T.eval ρ),(τ.eval ρ),(f.eval ρ)].get i,
          fun _ => c.eval ρ⟩ (a.eval ρ) := by
  have := force_at_anchor_sat_l Z.1 steel_branch_body steel_branch_closed ρ
    (fun i => [c,d,H,T,τ,f].get i) P U P a c
  have eq : (fun i : Fin 6 => (([c,d,H,T,τ,f].get i).eval ρ)) =
      (fun i => [c.eval ρ,d.eval ρ,H.eval ρ,T.eval ρ,τ.eval ρ,f.eval ρ].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))))
  rw [eq] at this
  exact this

private noncomputable def steel_force_non_real_m {n} (P U c τ a : Term n) : Formula 1 n :=
  force_at_m steel_not_real (fun i => [c,τ].get i) P U P a

include Z in
private theorem steel_force_non_real_sat_l {n} (ρ : Env M n) (P U c τ a : Term n) :
    Formula.satisfies ρ (steel_force_non_real_m P U c τ a) ↔
      Forces_d M (P.eval ρ) (U.eval ρ) (P.eval ρ) steel_not_real
        ⟨fun i => [c.eval ρ,τ.eval ρ].get i,fun _ => c.eval ρ⟩ (a.eval ρ) := by
  have := force_at_anchor_sat_l Z.1 steel_not_real steel_not_real_closed ρ
    (fun i => [c,τ].get i) P U P a c
  have eq : (fun i : Fin 2 => (([c,τ].get i).eval ρ)) =
      (fun i => [c.eval ρ,τ.eval ρ].get i) := funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  rw [eq] at this
  exact this

@[simp] private theorem steel_force_branch_m_freeClosed {n} (P U c d H T τ f a : Term n)
    (pP : P.freeSupport = []) (pU : U.freeSupport = []) (pc : c.freeSupport = [])
    (pd : d.freeSupport = []) (pH : H.freeSupport = []) (pT : T.freeSupport = [])
    (pτ : τ.freeSupport = []) (pf : f.freeSupport = []) (pa : a.freeSupport = []) :
    (steel_force_branch_m P U c d H T τ f a).FreeClosed :=
  force_at_closed_l _ _ _ _ _ _ steel_branch_closed
    (Fin.cases pc (Fin.cases pd (Fin.cases pH (Fin.cases pT (Fin.cases pτ (Fin.cases pf (fun i => i.elim0)))))))
    pP pU pP pa

@[simp] private theorem steel_force_non_real_m_freeClosed {n} (P U c τ a : Term n)
    (pP : P.freeSupport = []) (pU : U.freeSupport = []) (pc : c.freeSupport = [])
    (pτ : τ.freeSupport = []) (pa : a.freeSupport = []) :
    (steel_force_non_real_m P U c τ a).FreeClosed :=
  force_at_closed_l _ _ _ _ _ _ steel_not_real_closed
    (Fin.cases pc (Fin.cases pτ (fun i => i.elim0))) pP pU pP pa

set_predicate SteelSignedSelection / steelSignedSelection_m (P U c d H T S b τ p a f) in M using Z, Z.1
    satisfies steelSignedSelection_sat_l :=
  ⟪below_sat_l(P,U,P,a,p) ∧ below_sat_l(P,U,P,a,b) ∧
    (steel_force_non_real_sat_l(P,U,c,τ,a) ∨
      (fn_name_sat_l(P,U,P,a,c,d,f) ∧
        (steel_force_branch_sat_l(P,U,c,d,H,T,τ,f,a) ∨ steel_force_branch_sat_l(P,U,c,d,H,S,τ,f,a))))⟫

end Syntax

private def steel_env₂ (a b : M.Domain) : Env M 2 := ⟨fun i => [a,b].get i,fun _ => a⟩

private def steel_env₆ (a b c d f g : M.Domain) : Env M 6 :=
  ⟨fun i => [a,b,c,d,f,g].get i,fun _ => a⟩

section Select
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
variable {w Y H T S P U b c d h t s : M.Domain}
    (O : Cond_order_d M P U P) (bp : M.mem b P)

include C O bp in
set_option maxHeartbeats 1800000 in
private theorem steel_branch_candidate
    (count : ∃ x : Nat → M.Domain, Function.Surjective x)
    (top : ∀ p, M.mem p P → Entry_d M p b U)
    (cw : Check_d M b w c) (cd : Check_d M b Y d) (ch : Check_d M b H h)
    (ct : Check_d M b T t) (cs : Check_d M b S s)
    (cov : Cr_force_cover_d (M:=M) P U w Y H T S)
    {p τ : M.Domain} (pp : M.mem p P) (pn : p ≠ P) (nt : Name_d M P τ) :
    ∃ a f, SteelSignedSelection P U c d h t s b τ p a f := by
  obtain ⟨enum,onto⟩ := count
  obtain ⟨G,g,gp⟩ := internal_generic_l O enum onto pp pn
  let E := extension_l M Z P U P G
  let ZE := preserves_zf_l O Z g
  have gb := g.upward p b gp bp (top p pp)
  obtain ⟨e,ck,ef,ei⟩ := check_map_l O Z g gb
  have eg i := (gval_check_map_l O Z g gb e ck i (e i)).mpr rfl
  obtain ⟨x,vx⟩ := name_value_l (R:=U) (z:=P) (U:=G) nt
  by_cases real : Fn0_d (e w) (e w) x
  · have take {B v : M.Domain} (cv : Check_d M b B v)
        (hit : Tp_projection_d (kp_pair_l (ZF.modelsKP ZE)) (e w) (e w) (e Y) (e H) (e B) x) :
        ∃ a f, Below_d M P U P a p ∧ Below_d M P U P a b ∧
          Fn_name_d M P U P a c d f ∧
          Forces_d M P U P steel_branch_body (steel_env₆ c d h v τ f) a := by
      obtain ⟨β,fn,br,left⟩ := hit
      obtain ⟨f,_,vf⟩ := value_name_l β
      have q₀ := ck _ _ cw
      have vals : Env_val_d Z (steel_env₆ c d h v τ f) (steel_env₆ (e w) (e Y) (e H) (e B) x β) := by
        intro z
        cases z with
        | free _ => exact q₀
        | bound i => exact
            Fin.cases q₀ (Fin.cases (ck _ _ cd) (Fin.cases (ck _ _ ch) (Fin.cases (ck _ _ cv)
              (Fin.cases vx (Fin.cases vf (fun i => i.elim0)))))) i
      have tr : Formula.satisfies (steel_env₆ (e w) (e Y) (e H) (e B) x β) steel_branch_body :=
        (steelSignedBranch_sat_l ZE _ _ _ _ _ _ _).mpr ⟨fn,br,left⟩
      obtain ⟨j,gj,hj⟩ := (forcing_truth_l O Z g _ steel_branch_closed _ _ vals).mpr tr
      obtain ⟨k,gk,kj,kp⟩ := g.directed j p gj gp
      obtain ⟨n,u,v',gn,cu,cv',nf⟩ :=
        fn_name_of_value_l Z O g gb e eg vf (fn0_of_function_l (ZF.modelsKP ZE) fn)
      have uc := check_unique_l M Z.1 (check_ind_l M Z) b w u c cu cw
      have vd := check_unique_l M Z.1 (check_ind_l M Z) b Y v' d cv' cd
      subst u v'
      obtain ⟨a,ga,ak,an⟩ := g.directed k n gk gn
      have qa := g.proper a ga
      have qk := g.proper k gk
      have nP := (g.proper n gn).1
      have ap : Below_d M P U P a p := ⟨qa.1,qa.2,O.trans _ _ _ qa.1 qk.1 pp ak kp⟩
      have ab : Below_d M P U P a b := ⟨qa.1,qa.2,top a qa.1⟩
      have fnv : Fn_name_d M P U P a c d f := by
        refine ⟨nf.1,nf.2.1,nf.2.2.1,?_⟩
        exact (forces_regular_l O Z fn_body_m _ (fn_env_names_l nf.1 nf.2.1 nf.2.2.1)).1
          n a nP ⟨qa.1,qa.2,an⟩ nf.2.2.2
      exact ⟨a,f,ap,ab,fnv,(formula_eval_l O Z g _ steel_branch_closed _ _ vals).1.1
        j a (g.proper j gj).1 ⟨qa.1,qa.2,O.trans _ _ _ qa.1 qk.1 (g.proper j gj).1 ak kj⟩ hj⟩
    rcases cov.truth_l C O g e eg x real with yes | no
    · obtain ⟨a,f,ap,ab,fn,test⟩ := take ct yes
      exact ⟨a,f,ap,ab,.inr ⟨fn,.inl test⟩⟩
    · obtain ⟨a,f,ap,ab,fn,test⟩ := take cs no
      exact ⟨a,f,ap,ab,.inr ⟨fn,.inr test⟩⟩
  · have vals : Env_val_d Z (steel_env₂ c τ) (steel_env₂ (e w) x) := by
      intro z
      cases z with
      | free _ => exact ck _ _ cw
      | bound i => exact Fin.cases (ck _ _ cw) (Fin.cases vx (fun i => i.elim0)) i
    have tr : Formula.satisfies (steel_env₂ (e w) x) steel_not_real :=
      (Formula.satisfies_neg_iff _ _).mpr fun h => real ((fn0_sat_l ZE.1 _ _ _ _).mp h)
    obtain ⟨j,gj,hj⟩ := (forcing_truth_l O Z g _ steel_not_real_closed _ _ vals).mpr tr
    obtain ⟨a,ga,aj,ap⟩ := g.directed j p gj gp
    have qa := g.proper a ga
    exact ⟨a,τ,⟨qa.1,qa.2,ap⟩,⟨qa.1,qa.2,top a qa.1⟩,.inl
      ((formula_eval_l O Z g _ steel_not_real_closed _ _ vals).1.1 j a (g.proper _ gj).1 ⟨qa.1,qa.2,aj⟩ hj)⟩

set_predicate SteelSelectionPair / steelSelectionPair_m (P U c d h t s b i v) in M using Z, Z.1
    satisfies steelSelectionPair_sat_l :=
  ⟪∃ τ p a f, kpair0_sat_l(i,τ,p) ∧ kpair0_sat_l(v,a,f) ∧
    steelSignedSelection_sat_l(P,U,c,d,h,t,s,b,τ,p,a,f)⟫

include C O bp in
set_option maxHeartbeats 1800000 in
theorem steel_tower_signed_branch_rows
    (count : ∃ x : Nat → M.Domain, Function.Surjective x)
    (top : ∀ p, M.mem p P → Entry_d M p b U)
    (cw : Check_d M b w c) (cd : Check_d M b Y d) (ch : Check_d M b H h)
    (ct : Check_d M b T t) (cs : Check_d M b S s)
    (cov : Cr_force_cover_d (M:=M) P U w Y H T S)
    {δ A : M.Domain} (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w δ)
    (as' : M.CardinalLessOrEqual I A δ) (ps : M.CardinalLessOrEqual I P δ)
    (names : ∀ τ, M.mem τ A → Name_d M P τ) :
    ∃ N, M.CardinalLessOrEqual I N δ ∧
      (∀ l, M.mem l N → ∃ a f, KPair_d M l a f ∧ Below_d M P U P a b ∧
        Fn_name_d M P U P a c d f) ∧
      ∀ {G} (g : Generic_d M P U P G)
        (e : FullMap M (extension_l M Z P U P G)),
        (∀ z, Gval_d M P U P G z (e.map z)) →
        ∀ τ x, M.mem τ A → Qval_d M P U P G τ x → Fn0_d (e.map w) (e.map w) x →
          ∃ l a f, M.mem l N ∧ KPair_d M l a f ∧ G a ∧
            ∃ β, Qval_d M P U P G f β ∧
              (SteelSignedBranch (preserves_zf_l O Z g) (e.map w) (e.map Y) (e.map H) (e.map T) x β ∨
               SteelSignedBranch (preserves_zf_l O Z g) (e.map w) (e.map Y) (e.map H) (e.map S) x β) := by
  obtainₛ B,box := ⟪A × P⟫ using I
  let φ : BinarySchema 8 := ⟨closedₛ steelSelectionPair_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 1) .newest⟩
  let ρ : Env M 8 := ⟨fun i => [P,U,c,d,h,t,s,b].get i,fun _ => P⟩
  have read k v : φ.denote ρ k v ↔ SteelSelectionPair P U c d h t s b k v := by
    simp only [φ,schema_eval]
    rw [steelSelectionPair_sat_l C] <;> first | rfl | exact C
  have total k (kb : M.mem k B) : ∃ v, φ.denote ρ k v := by
    obtain ⟨τ,τa,p,pp,kp⟩ := (box k).mp kb
    have pn : p ≠ P := fun eq => KP.mem_irrefl_d K P (eq ▸ pp)
    obtain ⟨a,f,sel⟩ := steel_branch_candidate C O bp count top cw cd ch ct cs cov pp pn (names τ τa)
    obtain ⟨v,af⟩ := I.total a f
    exact ⟨v,(read _ _).mpr ⟨τ,p,a,f,kp,af,sel⟩⟩
  obtain ⟨L,collect⟩ := ZF.collection_exists_d Z φ ρ B total
  obtain ⟨F,ff,fr⟩ := ZFC.uniformize_formula_l I C φ ρ collect
  obtainₛ R,rng := ⟪ranₛ(F)⟫ using I
  obtainₛ N,nd := ⟪v ∈ R | ∃ a f, kpair0_sat_l(v,a,f) ∧
    below_sat_l(P,U,P,a,b) ∧ fn_name_sat_l(P,U,P,a,c,d,f)⟫
  have rF : M.IsSetFunctionFromTo I F B R :=
    ⟨ff.1,ff.2.1,fun i hi => by
      obtain ⟨v,_,iv⟩ := ff.2.2 i hi
      exact ⟨v,(rng v).mpr ⟨i,iv⟩,iv⟩⟩
  obtain ⟨u,uf⟩ := ZFC.surjection_bound_l I C rF (fun v vr => by
    obtain ⟨i,iv⟩ := (rng _).mp vr
    exact ⟨i,ff.input_mem_of_pairMember iv,iv⟩)
  obtain ⟨j,jf⟩ := ZF.infinite_product_l I Z hw inf as' ps box
  obtain ⟨ι,inj⟩ := ZF.exists_inclusionInjection Z I (fun v vn => ((nd v).mp vn).1)
  obtain ⟨z,zf⟩ := ZF.exists_compositionInjection Z I inj uf
  refine ⟨N,ZF.exists_compositionInjection Z I zf jf,fun l ln => ((nd l).mp ln).2,?_⟩
  intro G g e ground τ x τa value real
  have gb : G b := by
    obtain ⟨p,gp⟩ := g.inhabited
    exact g.upward p b gp bp (top p (g.proper _ gp).1)
  obtain ⟨k,ck,_,_⟩ := check_map_l O Z g gb
  have ke : k = e.map := funext fun a => (gval_check_map_l O Z g gb k ck _ _).mp (ground a)
  subst k
  obtainₛ D,ds := ⟪a ∈ P | ∃ p ∈ P, ∃ i v f,
    kpair0_sat_l(i,τ,p) ∧ kpair0_sat_l(v,a,f) ∧ rd_entry0_sat_l(i,v,F)⟫
  have chosen {a} (aD : M.mem a D) : ∃ p i v f, KPair_d M i τ p ∧ KPair_d M v a f ∧
      Rd_entry_d i v F ∧ SteelSignedSelection P U c d h t s b τ p a f := by
    obtain ⟨_,p,_,i,v,f,ip,af,iv⟩ := (ds a).mp aD
    obtain ⟨τ',p',a',f',ip',af',sel⟩ := (read _ _).mp (fr _ _ iv)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ip ip'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M af af'
    exact ⟨p,i,v,f,ip,af,iv,sel⟩
  have dense : Dense_set_d M P U P D := by
    refine ⟨fun a ad => ⟨((ds a).mp ad).1,fun eq => KP.mem_irrefl_d K P (eq ▸ ((ds a).mp ad).1)⟩,fun p pp pn => ?_⟩
    obtain ⟨i,ip⟩ := I.total τ p
    obtain ⟨v,_,iv⟩ := ff.2.2 i ((box i).mpr ⟨τ,τa,p,pp,ip⟩)
    obtain ⟨τ',p',a,f,ip',af,sel⟩ := (read _ _).mp (fr _ _ iv)
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ip ip'
    exact ⟨a,sel.1,(ds a).mpr ⟨sel.1.1,p,pp,i,v,f,ip,af,iv⟩⟩
  obtain ⟨p,gp⟩ := g.inhabited
  obtain ⟨a,ga,aD⟩ := g.meets p gp D (fun q hq => dense.2 q hq.1 hq.2.1)
  obtain ⟨p,i,l,f,ip,lp,il,ap,ab,sel⟩ := chosen aD
  have ze := preserves_zf_l O Z g
  rcases sel with nonreal | ⟨fn,trueBranch⟩
  · have vals : Env_val_d Z (steel_env₂ c τ) (steel_env₂ (e.map w) x) := by
      intro z
      cases z with
      | free _ => exact ck _ _ cw
      | bound i => exact Fin.cases (ck _ _ cw) (Fin.cases value (fun i => i.elim0)) i
    have bot := (forcing_truth_l O Z g _ steel_not_real_closed _ _ vals).mp ⟨a,ga,nonreal⟩
    exact (((Formula.satisfies_neg_iff _ _).mp bot) ((fn0_sat_l ze.1 _ _ _ _).mpr real)).elim
  · obtain ⟨β,val⟩ := name_value_l (R:=U) (z:=P) (U:=G) fn.2.2.1
    have check {B b' : M.Domain} (cb : Check_d M b B b')
        (yes : Forces_d M P U P steel_branch_body (steel_env₆ c d h b' τ f) a) :
        SteelSignedBranch ze (e.map w) (e.map Y) (e.map H) (e.map B) x β := by
      have q₀ := ck _ _ cw
      have vals : Env_val_d Z (steel_env₆ c d h b' τ f)
          (steel_env₆ (e.map w) (e.map Y) (e.map H) (e.map B) x β) := by
        intro z
        cases z with
        | free _ => exact q₀
        | bound i => exact Fin.cases q₀ (Fin.cases (ck _ _ cd) (Fin.cases (ck _ _ ch) (Fin.cases (ck _ _ cb)
            (Fin.cases value (Fin.cases val (fun i => i.elim0)))))) i
      exact (steelSignedBranch_sat_l ze _ _ _ _ _ _ _).mp
        ((forcing_truth_l O Z g _ steel_branch_closed _ _ vals).mp ⟨a,ga,yes⟩)
    exact ⟨l,a,f,(nd _).mpr ⟨(rng _).mpr ⟨i,il⟩,a,f,lp,ab,fn⟩,lp,ga,β,val,
      trueBranch.imp (check ct) (check cs)⟩
end Select

#print axioms steel_tower_signed_branch_rows
end UltimateL.Intro.WeakCollapse.ReflectingMeasures
