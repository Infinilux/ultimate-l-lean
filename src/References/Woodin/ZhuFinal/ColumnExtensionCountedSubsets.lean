import ColumnAllCodeTables
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {W Q M : Structure.{0}} (AC : W.Models ZFC) (V : Q.Models ZF) (Z : M.Models ZF)
local_alias "T" => ZFC.models_zf_l AC
local_alias "I" => kp_pair_l (ZF.modelsKP T)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "L" => kp_pair_l (ZF.modelsKP V)

include AC V Z in
theorem mathias_extension_subsets_counted (e : FullMap W M) (q : FullMap Q M)
    {w P R F X U b : W.Domain} {v B h' enum : Q.Domain} {H : M.Domain}
    (hw : W.IsOmega w) (real : Baire_d L v B)
    (pc : ∀ p,W.mem p P ↔ MathiasCondition T w F X U p)
    (Fhc : HCActual (M:=W) w F)
    (hc : ∀ p,W.mem p P → HCActual (M:=W) w p)
    (ccc : Ccc_d W I w P R P)
    (O : Cond_order_d W P R P) (hH : M.MemberSubset H (e.map P))
    (gen : Generic_d W P R P (fun p=>M.mem (e.map p) H)) (hb : M.mem (e.map b) H)
    (j : FullMap (extension_l W T P R P (fun p=>M.mem (e.map p) H)) M)
    (law : ∀ x,ActualQValue T e P R P H x (j.map x))
    (fn : Q.IsSetFunctionFromTo L enum v B)
    (covers : ∀ r,Fn0_d w w r → ∃ i c,Rd_entry_d i c enum ∧ q.map c=e.map r)
    (fit : ∀ p t C,KPair_d W p t C → MathiasTree T w F X U t C →
      (M.mem (e.map p) H ↔ TreeFits (M:=M) (e.map F) (q.map h') (e.map t) (e.map C))) :
    ∃ A E,Q.IsSetFunctionFromTo L E v A ∧ Q.IsSetSurjectiveOnto L E v A ∧
      ∀ u : (extension_l W T P R P (fun p=>M.mem (e.map p) H)).Domain,
      M.MemberSubset (j.map u) (e.map w) → M.mem (j.map u) (q.map A) := by
  have wv := (image_omega_kp_l e.map e.inj e.full T (ZF.modelsKP Z) hw).eq_l Z.1
    (image_omega_kp_l q.map q.inj q.full V (ZF.modelsKP Z) real.1)
  have cap r (rf : Fn0_d w w r) : ∃ c,q.map c=e.map r := by
    obtain ⟨i,c,ic,ce⟩ := covers r rf
    exact ⟨c,ce⟩
  obtain ⟨F',F'e⟩ := hc_ground_reals_capture T V Z e q hw real.1 cap Fhc
  obtain ⟨o,oe,ow⟩ := real.1.1.1
  obtain ⟨f,g,idx⟩ := kc_index_exists_l V real.1
  obtain ⟨A,⟨E,ef,eo⟩,spec⟩ := all_code_tables_countable V real idx fn (o:=o) (B:=F') (h:=h')
  refine ⟨A,E,ef,eo,?_⟩
  intro u sub
  obtain ⟨C,CHC,shape,read⟩ := actual_ccc_subset_table AC Z e O hH gen hb j law hw ccc hc (u:=u)
  obtain ⟨r,c,C',rf,ce,decoded,C'e⟩ := hc_capture_actual_code T V Z e q hw real.1 oe idx cap CHC
  obtain ⟨i,c',ic,ce'⟩ := covers r rf
  have cc : c'=c := q.inj (ce'.trans ce.symm)
  subst c'
  have read' n (nw : M.mem n (q.map v)) :
      M.mem n (j.map u) ↔ TreeTableRead (M:=M) (q.map F') (q.map C') (q.map h') n := by
    have base := read n (wv.symm ▸ nw)
    rw [F'e,C'e]
    refine base.trans ⟨?_,?_⟩
    · rintro ⟨r',p,nr,pr,ph⟩
      obtain ⟨n',a,na,nn,ra⟩ := image_entry_pull_l (ZF.modelsKP T) Z.1 e.map e.inj e.full nr
      subst r'
      obtain ⟨p',pa,rfl⟩ := (e.full a p).mp pr
      obtain ⟨t,D,pair,tree⟩ := (pc p').mp (shape n' a p' na pa)
      exact ⟨e.map a,e.map p',nr,e.mem.mpr pa,e.map t,e.map D,image_kpair_l e.map e.full pair,(fit p' t D pair tree).mp ph⟩
    · rintro ⟨r',p,nr,pr,t,D,pair,tf⟩
      obtain ⟨n',a,na,nn,ra⟩ := image_entry_pull_l (ZF.modelsKP T) Z.1 e.map e.inj e.full nr
      subst r'
      obtain ⟨p',pa,rfl⟩ := (e.full a p).mp pr
      obtain ⟨s,V',ps,tree⟩ := (pc p').mp (shape n' a p' na pa)
      obtain ⟨et,eD⟩ := kpair_injective_l M (image_kpair_l e.map e.full ps) pair
      exact ⟨e.map a,e.map p',nr,e.mem.mpr pa,(fit p' s V' ps tree).mpr (et.symm ▸ eD.symm ▸ tf)⟩
  have sub' : M.MemberSubset (j.map u) (q.map v) := wv ▸ sub
  obtain ⟨a,ae⟩ := tree_table_subset_capture V Z q sub' read'
  have ar n : Q.mem n a ↔ Q.mem n v ∧ TreeTableRead (M:=Q) F' C' h' n := by
    constructor
    · intro na
      have nu : M.mem (q.map n) (j.map u) := ae ▸ q.mem.mpr na
      have nv := q.mem.mp (sub' _ nu)
      exact ⟨nv,(tree_table_read_image V Z q).mpr ((read' _ (q.mem.mpr nv)).mp nu)⟩
    · rintro ⟨nv,rt⟩
      exact q.mem.mp (ae.symm ▸ ((read' _ (q.mem.mpr nv)).mpr ((tree_table_read_image V Z q).mp rt)))
  exact ae ▸ q.mem.mpr (spec i c C' a ic decoded ar)
#print axioms mathias_extension_subsets_counted
end UltimateL.RouteCol
