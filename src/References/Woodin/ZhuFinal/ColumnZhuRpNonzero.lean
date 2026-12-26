import ColumnZhuFixedSymmetricFactor

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {N : Structure.{0}} (NZ : N.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP NZ)
local_alias "ext" => YesMetaZFC.Model.Forcing.Internal.extension_l
set_option maxHeartbeats 5500000

/-- Padding a zero-prefix real to the actual first nonempty prefix
uses its singleton forcing's regular map to the true maximum.
Both inclusions preserve the same checked natural coordinates, so
the full real graph remains literally the originally named value. -/
theorem zhu_Rp_nonzero_iff
    {o n₁ ω η P R W : N.Domain} (hw : N.IsOmega ω)
    (empty : ∀x,¬N.mem x o) (nw₁ : N.mem n₁ ω) (succ : N.SuccessorOf n₁ o)
    (heights : N.IsSetFunctionFromTo I η ω W) (prod : Fp_product_d NZ ω η P R)
    {G : N.Domain→Prop} (g : Generic_d N P R P G)
    {x : (ext N NZ P R P G).Domain} :
    Rp_value_d NZ ω η P R G x↔ZhuRpNonzero NZ o ω η P R G x := by
  constructor
  · rintro ⟨n,C,S,b,nw,stage,j0,base0,τ,y,ty,tx,fy⟩
    rcases Classical.em (n=o) with eq|ne
    · subst n
      obtain ⟨C₁,S₁,b₁,first⟩ := prod.stage_l NZ hw nw₁ heights
      let H0 := fun p=>N.mem p C∧G p
      let H1 := fun p=>N.mem p C₁∧G p
      let X0 := ext N NZ C S C H0
      let X1 := ext N NZ C₁ S₁ C₁ H1
      let X := ext N NZ P R P G
      let O0 := stage.stage.order_l NZ
      let O1 := first.stage.order_l NZ
      let O := prod.order_l NZ
      obtain ⟨g0,i0,i0i,i0f,i0v,i0g⟩ := stage.stage.extension_l NZ prod hw nw heights g
      obtain ⟨g1,i1,i1i,i1f,i1v,i1g⟩ := first.stage.extension_l NZ prod hw nw₁ heights g
      have X0Z := preserves_zf_l O0 NZ g0
      have X1Z := preserves_zf_l O1 NZ g1
      have XZ := preserves_zf_l O NZ g
      have ep p (hp : N.mem p C) : ∀ a,¬N.mem a p := by
        intro a ap
        let fp := (stage.stage.conditions p).mp hp
        obtain ⟨i,s,pp⟩ := fp.function.1 a ap
        exact empty i ((fp.domain i).mpr ⟨s,a,pp,ap⟩)
      have sole p (hp : N.mem p C) : p=b :=
        NZ.1.eq_of_same_members _ _ fun a=>⟨fun ha=>(ep p hp a ha).elim,fun ha=>(ep b stage.member a ha).elim⟩
      obtain ⟨z,zp⟩ := I.total b b₁
      obtain ⟨Γ,Γp⟩ := KP.exists_pair (ZF.modelsKP NZ) z z
      have gr p q : Entry_d N p q Γ↔p=b∧q=b₁ := by
        constructor
        · rintro ⟨u,pp,ug⟩
          have eq := ((Γp u).mp ug).elim id id
          exact kpair_injective_l N (eq ▸ pp) zp
        · rintro ⟨rfl,rfl⟩
          exact ⟨z,zp,(Γp z).mpr (.inl rfl)⟩
      have bH : H0 b := by
        obtain ⟨p,pH⟩ := g0.inhabited
        exact (sole p (g0.proper p pH).1) ▸ pH
      have b1H : H1 b₁ := by
        obtain ⟨p,pH⟩ := g1.inhabited
        exact g1.upward p b₁ pH first.member (first.top p (g1.proper p pH).1)
      have nz {p D : N.Domain} (h : N.mem p D) : p≠D :=
        fun eq=>KP.mem_irrefl_d (ZF.modelsKP NZ) D (eq ▸ h)
      have reg : Reg_map_d N C S C C₁ S₁ C₁ Γ := by
        refine ⟨?_,?_,?_,?_,?_⟩
        · intro p hp _
          exact ⟨b₁,(gr p b₁).mpr ⟨sole p hp,rfl⟩⟩
        · intro p q pq
          obtain ⟨rfl,rfl⟩ := (gr p q).mp pq
          exact ⟨stage.member,nz stage.member,first.member,nz first.member⟩
        · intro p q u v pu qv pq
          obtain ⟨ep,eu⟩ := (gr p u).mp pu
          obtain ⟨eq,ev⟩ := (gr q v).mp qv
          rw [eu,ev]
          exact O1.refl b₁ first.member
        · intro p q u v pu qv cmp
          obtain ⟨ep,eu⟩ := (gr p u).mp pu
          obtain ⟨eq,ev⟩ := (gr q v).mp qv
          rw [ep,eq]
          exact ⟨b,⟨stage.member,nz stage.member,O0.refl b stage.member⟩,O0.refl b stage.member⟩
        · intro p pp pz q u qu pu
          refine ⟨b,stage.member,nz stage.member,?_⟩
          intro q v qv qb
          obtain ⟨rfl,rfl⟩ := (gr q v).mp qv
          exact ⟨p,⟨pp,pz,O1.refl p pp⟩,first.top p pp⟩
      have pull : Pull_generic_d N Γ H1=H0 := by
        funext p
        apply propext
        exact ⟨fun ⟨q,pq,qH⟩=>((gr p q).mp pq).1.symm ▸ bH,
          fun pH=>⟨b₁,(gr p b₁).mpr ⟨sole p (g0.proper p pH).1,rfl⟩,b1H⟩⟩
      have lift := stage_extension_l O0 O1 NZ reg g1 (show ∃ p,Pull_generic_d N Γ H1 p from
        ⟨b,b₁,(gr b b₁).mpr ⟨rfl,rfl⟩,b1H⟩)
      rw [pull] at lift
      obtain ⟨e,ev,ef,ei⟩ := lift
      have eg a : Gval_d N C₁ S₁ C₁ H1 a (e (j0 a)) := by
        obtain ⟨p,s,hp,cs,sv⟩ := base0 a
        obtain ⟨t,ct,_,_⟩ := zf_check_l N NZ first.member a
        have mp := nmap_check_l NZ
          (fun r=> (gr p r).trans ⟨And.right,fun h=>⟨sole p (g0.proper p hp).1,h⟩⟩) cs ct
        exact ⟨b₁,t,b1H,ct,ev (j0 a) s t sv mp⟩
      have fy' := (zhu_full_fn0_iff X0Z X1Z e ei ef).mp fy
      let F0 : FullMap X0 X := ⟨i0,i0i,i0f⟩
      have ff : ∀ a z,X.mem z (i1 (e a))↔∃ b,X0.mem b a∧i1 (e b)=z := by
        intro a z
        constructor
        · intro hz
          obtain ⟨b,be,rfl⟩ := (i1f (e a) z).mp hz
          obtain ⟨c,ca,rfl⟩ := (ef a b).mp be
          exact ⟨c,ca,rfl⟩
        · rintro ⟨b,ba,rfl⟩
          exact (i1f (e a) (i1 (e b))).mpr ⟨e b,(ef a (e b)).mpr ⟨b,ba,rfl⟩,rfl⟩
      let F1 : FullMap X0 X := ⟨i1∘e,i1i.comp ei,ff⟩
      obtain ⟨a,acheck,afull,ainj⟩ := check_map_l O0 NZ g0 bH
      have ag u := (gval_check_map_l O0 NZ g0 bH a acheck u (a u)).mpr rfl
      have same0 u : a u=j0 u := (ag u).unique_l O0 NZ g0 (base0 u)
      have agree d (hd : X0.mem d (j0 ω)) : F0.map d=F1.map d := by
        obtain ⟨u,uw,ud⟩ := (afull ω d).mp ((same0 ω).symm ▸ hd)
        have eq := (same0 u).symm.trans ud
        rw [←eq]
        exact (i0g u (j0 u) (base0 u)).unique_l O NZ g (i1g u (e (j0 u)) (eg u))
      have exact : i0 y=i1 (e y) := zhu_full_function_equal X0Z XZ F0 F1 fy agree agree
      have samex := qval_unique_l (i0v y τ ty) tx
      obtain ⟨σ,_,sy⟩ := value_name_l (e y)
      have fullValue : Qval_d N P R P G σ x := (exact.symm.trans samex) ▸ i1v (e y) σ sy
      exact ⟨n₁,C₁,S₁,b₁,nw₁,fun eq=>empty o (eq ▸ succ.predecessor_mem),first,e∘j0,eg,σ,e y,sy,fullValue,fy'⟩
    · exact ⟨n,C,S,b,nw,ne,stage,j0,base0,τ,y,ty,tx,fy⟩
  · rintro ⟨n,C,S,b,nw,ne,stage,j,base,τ,y,ty,tx,fy⟩
    exact ⟨n,C,S,b,nw,stage,j,base,τ,y,ty,tx,fy⟩

#print axioms zhu_Rp_nonzero_iff
end UltimateL.RouteCol
