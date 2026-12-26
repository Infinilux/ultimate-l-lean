import UBRelativeSectionCode
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

set_predicate RelSection / relSection_m (D F V g) in M using J,Z.1 :=
  ⟪fn0_sat_l(D,V,g) ∧ ∀ d a v, rd_entry0_sat_l(d,a,F) → rd_entry0_sat_l(d,v,g) → v ∈ a⟫
set_predicate RelSectionSet / relSectionSet_m (D F V X) in M :=
  ⟪∀ g, g ∈ X ↔ RelSection(D,F,V,g)⟫

include Z in
theorem relative_sections_exist (D F V : M.Domain) : ∃ X,RelSectionSet D F V X := by
  obtain ⟨P,prod⟩ := KP.kprod_exists_l K D V
  obtainₛ X,h := ⟪g ∈ 𝒫(P) | RelSection(D,F,V,g)⟫
  refine ⟨X,fun g => (h g).trans ⟨And.right,fun sec => ⟨?_,sec⟩⟩⟩
  intro p pg
  obtain ⟨d,dd,v,vV,dp⟩ := sec.1.1 p pg
  exact (prod p).mpr ⟨d,dd,v,vV,dp⟩

theorem relEq_refl {D U V g : M.Domain} (ultra : IsFilter_d (ℳ:=M) D U)
    (gf : M.IsSetFunctionFromTo J g D V) : RelEq U g g := by
  exact ⟨D,ultra.2.1,fun d dd => (gf.2.2 d dd).elim fun v hv => ⟨v,hv.2,hv.2⟩⟩

theorem relEq_symm {U g h : M.Domain} (eq : RelEq U g h) : RelEq U h g := by
  obtain ⟨A,au,law⟩ := eq
  exact ⟨A,au,fun d da => (law d da).elim fun v hv => ⟨v,hv.2,hv.1⟩⟩

theorem relEq_trans {D U g h k : M.Domain} (ultra : IsFilter_d (ℳ:=M) D U)
    (hf : M.IsSetFunction J h) (gh : RelEq U g h) (hk : RelEq U h k) : RelEq U g k := by
  obtain ⟨A,au,a⟩ := gh
  obtain ⟨B,bu,b⟩ := hk
  obtain ⟨C,cu,ca,cb⟩ := ultra.2.2.2 A B au bu
  refine ⟨C,cu,fun d dc => ?_⟩
  obtain ⟨v,gv,hv⟩ := a d (ca d dc)
  obtain ⟨v',hv',kv⟩ := b d (cb d dc)
  have eq : v'=v := hf.2 _ _ _ hv' hv
  exact ⟨v,gv,eq ▸ kv⟩

set_predicate RelClass / relClass_m (U X g q) in M :=
  ⟪∀ h,h ∈ q ↔ h ∈ X ∧ RelEq(U,g,h)⟫
set_predicate RelQuotient / relQuotient_m (U X Q) in M :=
  ⟪∀ q,q ∈ Q ↔ ∃ g ∈ X,RelClass(U,X,g,q)⟫

include Z in
theorem relative_class_exists (U X g : M.Domain) : ∃ q,RelClass U X g q := by
  obtainₛ q,s := ⟪h ∈ X | RelEq(U,g,h)⟫
  exact ⟨q,s⟩
include Z in
theorem relative_quotient_exists (U X : M.Domain) : ∃ Q,RelQuotient U X Q := by
  obtainₛ Q,s := ⟪q ∈ 𝒫(X) | ∃ g ∈ X,RelClass(U,X,g,q)⟫
  exact ⟨Q,fun q => (s q).trans ⟨And.right,fun ⟨g,gx,cl⟩ =>
    ⟨fun h hq => ((cl h).mp hq).1,g,gx,cl⟩⟩⟩

include Z in
theorem relative_class_mod_eq {D F V U X g h q r : M.Domain}
    (ultra : IsFilter_d (ℳ:=M) D U) (secs : RelSectionSet D F V X)
    (gx : M.mem g X) (hx : M.mem h X)
    (gq : RelClass U X g q) (hr : RelClass U X h r) (eq : RelEq U g h) :
    q=r := by
  have gfn := fn0_function_l K ((secs g).mp gx).1
  have hfn := fn0_function_l K ((secs h).mp hx).1
  apply Z.1.eq_of_same_members
  intro k
  refine (gq k).trans ((and_congr_right fun _ => ?_).trans (hr k).symm)
  exact ⟨fun gk => relEq_trans Z ultra gfn.1 (relEq_symm eq) gk,
    fun hk => relEq_trans Z ultra hfn.1 eq hk⟩

/-- Pack digit and real strategy code into one true real using the
same fixed clock as the original response game. -/
set_predicate RelPackedCode / relPackedCode_m (w R S E L H idx z p g) in M using J,Z.1,Z :=
  ⟪∃ n ∈ w, ∃ c ∈ R, ∃ a ∈ R,re_sat_l(L,p,a) ∧ rd_entry0_sat_l(z,n,a) ∧
    re_sat_l(H,p,c) ∧ relSectionCode_sat_l(w,R,S,E,L,H,idx,n,c,g)⟫

theorem relative_pack_code {w R S E L H idx z n c g : M.Domain}
    (real : Baire_d J w R) (clock : Turns Z w L H) (zw : M.mem z w)
    (nw : M.mem n w) (cr : M.mem c R) (code : RelSectionCode Z w R S E L H idx n c g) :
    ∃ p,M.mem p R ∧ RelPackedCode Z w R S E L H idx z p g := by
  obtain ⟨a,af,read⟩ := fn0_constant_l K (A:=w) nw
  have fa := fn0_function_l K af
  obtain ⟨p,pf,l,h⟩ := clock.join fa ((real.2 c).mp cr)
  exact ⟨p,(real.2 p).mpr pf,n,nw,c,cr,a,(real.2 a).mpr fa,l,(read z n).mpr ⟨zw,rfl⟩,h,code⟩

theorem packed_code_unique_mod {w R S D U E T idx L H z p g h : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (space : RelDegreeSpace R S D) (law : RelMartin R S D U)
    (words : Fseq_space_d J w w T) (num : Gs_number_d J w T idx) (clock : Turns Z w L H)
    (uniform : ∀ y A (seed : Seed (M:=M) S y A),
      let W := la_model_zf_l A Z seed.transitive
      ∃ v l h : (relativeModel Z A).Domain,
        v.val=w ∧ l.val=L ∧ h.val=H ∧ Turns W v l h)
    (enum : M.IsSetFunction J E) (gfn : M.IsSetFunction J g) (hfn : M.IsSetFunction J h)
    (enum_fn : ∀ x e,Rd_entry_d x e E → M.IsSetFunction J e)
    (gcode : RelPackedCode Z w R S E L H idx z p g)
    (hcode : RelPackedCode Z w R S E L H idx z p h) :
    RelEq U g h := by
  obtain ⟨n,nw,c,cr,a,ar,l,za,r,gc⟩ := gcode
  obtain ⟨m,mw,c',cr',a',ar',l',za',r',hc⟩ := hcode
  have eqa : a'=a := re_unique_l J Z.1 l' l
  subst a'
  have eqc : c'=c := re_unique_l J Z.1 r' r
  subst c'
  have eqn : m=n := ((real.2 a).mp ar).1.2 _ _ _ za' za
  subst m
  exact section_code_unique_mod Z real ad space law words num clock uniform cr enum gc hc gfn hfn enum_fn

/-- A set-internal surjection from reals onto the actual quotient,
provided each local factor can be enumerated on a positive input set.
This is the cardinal bound needed in Larson 7.13. -/
theorem relative_quotient_surjected {w R S P D U F G E Y V X Q : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J)
    (space : RelDegreeSpace R S D) (law : RelMartin R S D U)
    (cc : FilterZF.Cc_d w D U) (sub : M.MemberSubset G R) (positive : RelPositive R S G)
    (enum : M.IsSetFunctionFromTo J E G Y)
    (good : ∀ x e,Rd_entry_d x e E → RelEnumWitness Z w R S P F x e)
    (ff : M.IsSetFunction J F) (secs : RelSectionSet D F V X)
    (quo : RelQuotient U X Q) (nonempty : ∃ q,M.mem q Q) :
    ∃ H,M.IsSetFunctionFromTo J H R Q ∧ M.IsSetSurjectiveOnto J H R Q := by
  have ultra := relative_martin_maximal Z real ad space law
  obtain ⟨q0,q0Q⟩ := nonempty
  obtain ⟨z,_,zw⟩ := real.1.1.1
  obtain ⟨T,words⟩ := ZF.fseq_space_exists_l J Z real.1 w
  obtain ⟨idx,num⟩ := gs_number_exists_l J Z real.1 words
  obtain ⟨L,H,clock,uniform⟩ := relative_clock Z (S:=S) real.1
  have enum_fn x e (xe : Rd_entry_d x e E) : M.IsSetFunction J e := by
    obtain ⟨_,_,_,_,_,ef,_⟩ := good x e xe
    exact ef.1
  obtainₛ C,un := ⟪R ∪ Q⟫
  obtainₛ W,_rel,rw := ⟪p,q ∈ C | q ∈ Q ∧ ∃ g ∈ X,RelClass(U,X,g,q) ∧
    RelPackedCode(w,R,S,E,L,H,idx,z,p,g)⟫ using J
  have uniq p q r (pq : Rd_entry_d p q W) (pr : Rd_entry_d p r W) : q=r := by
    obtain ⟨_,_,qq,g,gx,gq,gc⟩ := (rw p q).mp pq
    obtain ⟨_,_,rq,h,hx,hr,hc⟩ := (rw p r).mp pr
    have gf := fn0_function_l K ((secs g).mp gx).1
    have hf := fn0_function_l K ((secs h).mp hx).1
    exact relative_class_mod_eq Z ultra.1 secs gx hx gq hr
      (packed_code_unique_mod Z real ad space law words num clock uniform enum.1 gf.1 hf.1 enum_fn gc hc)
  have all q (qq : M.mem q Q) : ∃ p,M.mem p R ∧ Rd_entry_d p q W := by
    obtain ⟨g,gx,gq⟩ := (quo q).mp qq
    have sec := (secs g).mp gx
    obtain ⟨n,c,nw,cr,code⟩ := section_code_exists Z real ad space law cc sub positive enum good ff
      (fn0_function_l K sec.1) (fun d v a dv da => sec.2 d a v da dv) words num clock uniform
    obtain ⟨p,pr,pc⟩ := relative_pack_code Z real clock zw nw cr code
    exact ⟨p,pr,(rw p q).mpr ⟨(un p).mpr (.inl pr),(un q).mpr (.inr qq),qq,g,gx,gq,pc⟩⟩
  obtainₛ (point) A,af,read := ⟪p ∈ R ↦ q ∈ Q | rd_entry0_sat_l(p,q,W) ∨
      ((∀ r ∈ Q, ¬ rd_entry0_sat_l(p,r,W)) ∧ q = q0)⟫ using J
  case value =>
    intro p pp
    by_cases yes : ∃ q,M.mem q Q ∧ Rd_entry_d p q W
    · obtain ⟨q,qq,pq⟩ := yes
      exact ⟨q,qq,.inl pq,fun r h => h.elim (fun pr => (uniq p r q pr pq).symm)
        (fun no => (no.1 q qq pq).elim)⟩
    · exact ⟨q0,q0Q,.inr ⟨fun r rq pr => yes ⟨r,rq,pr⟩,rfl⟩,
        fun r h => h.elim (fun pr => (yes ⟨r,((rw p r).mp pr).2.2.1,pr⟩).elim) (fun h => h.2.symm)⟩
  exact ⟨A,af,fun q qq => (all q qq).elim fun p hp => ⟨p,hp.1,(read p q).mpr ⟨hp.1,.inl hp.2⟩⟩⟩

#print axioms relative_sections_exist
#print axioms relative_quotient_exists
#print axioms relative_quotient_surjected
end UltimateL.HODSeat.RelativeDegree
