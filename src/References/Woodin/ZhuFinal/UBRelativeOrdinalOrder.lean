import UBRelativeQuotient
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_predicate RelLt / relLt_m (U g h) in M :=
  ⟪∃ A ∈ U, ∀ d ∈ A, ∃ v t,rd_entry0_sat_l(d,v,g) ∧ rd_entry0_sat_l(d,t,h) ∧ v ∈ t⟫

theorem relLt_irrefl {D U g : M.Domain} (ultra : Maximal_d (ℳ:=M) D U) (gf : M.IsSetFunction J g) :
    ¬ RelLt U g g := by
  rintro ⟨A,au,law⟩
  obtain ⟨d,da⟩ := ultra.2.1 A au
  obtain ⟨v,t,dv,dt,vt⟩ := law d da
  exact KP.mem_irrefl_d K v (gf.2 d t v dt dv ▸ vt)

theorem relLt_trans {D U g h k : M.Domain} (ultra : IsFilter_d (ℳ:=M) D U)
    (hf : M.IsSetFunction J h)
    (ord : ∀ d t,Rd_entry_d d t k → M.IsOrdinal t)
    (gh : RelLt U g h) (hk : RelLt U h k) : RelLt U g k := by
  obtain ⟨A,au,a⟩ := gh
  obtain ⟨B,bu,b⟩ := hk
  obtain ⟨C,cu,ca,cb⟩ := ultra.2.2.2 A B au bu
  refine ⟨C,cu,fun d dc => ?_⟩
  obtain ⟨v,t,dv,dt,vt⟩ := a d (ca d dc)
  obtain ⟨t',u,dt',du,tu⟩ := b d (cb d dc)
  have eq : t'=t := hf.2 d t' t dt' dt
  subst t'
  exact ⟨v,u,dv,du,(ord d u du).transitive t tu v vt⟩

theorem relLt_left {D U g g' h : M.Domain} (ultra : IsFilter_d (ℳ:=M) D U)
    (gf : M.IsSetFunction J g) (eq : RelEq U g g') (lt : RelLt U g h) : RelLt U g' h := by
  obtain ⟨A,au,a⟩ := eq
  obtain ⟨B,bu,b⟩ := lt
  obtain ⟨C,cu,ca,cb⟩ := ultra.2.2.2 A B au bu
  refine ⟨C,cu,fun d dc => ?_⟩
  obtain ⟨v,dv,dv'⟩ := a d (ca d dc)
  obtain ⟨t,u,dt,du,tu⟩ := b d (cb d dc)
  have e : t=v := gf.2 d t v dt dv
  exact ⟨v,u,dv',du,e ▸ tu⟩

theorem relLt_right {D U g h h' : M.Domain} (ultra : IsFilter_d (ℳ:=M) D U)
    (hf : M.IsSetFunction J h) (eq : RelEq U h h') (lt : RelLt U g h) : RelLt U g h' := by
  obtain ⟨A,au,a⟩ := eq
  obtain ⟨B,bu,b⟩ := lt
  obtain ⟨C,cu,ca,cb⟩ := ultra.2.2.2 A B au bu
  refine ⟨C,cu,fun d dc => ?_⟩
  obtain ⟨v,dv,dv'⟩ := a d (ca d dc)
  obtain ⟨t,u,dt,du,tu⟩ := b d (cb d dc)
  have e : u=v := hf.2 d u v du dv
  exact ⟨t,v,dt,dv',e ▸ tu⟩

theorem relLt_compare {D U V g h : M.Domain} (ultra : Maximal_d (ℳ:=M) D U)
    (gf : M.IsSetFunctionFromTo J g D V) (hf : M.IsSetFunctionFromTo J h D V)
    (og : ∀ d v,Rd_entry_d d v g → M.IsOrdinal v)
    (oh : ∀ d v,Rd_entry_d d v h → M.IsOrdinal v) :
    RelEq U g h ∨ RelLt U g h ∨ RelLt U h g := by
  obtainₛ P,pow := ⟪𝒫(D)⟫
  obtainₛ A,sa := ⟪d ∈ D | ∃ v,rd_entry0_sat_l(d,v,g) ∧ rd_entry0_sat_l(d,v,h)⟫
  obtainₛ B,sb := ⟪d ∈ D | d ∉ A⟫
  rcases maximal_decides_d K pow ultra (fun d da => ((sa d).mp da).1) sb with au|bu
  · exact .inl ⟨A,au,fun d da => ((sa d).mp da).2⟩
  obtainₛ C,sc := ⟪d ∈ D | ∃ v t,rd_entry0_sat_l(d,v,g) ∧ rd_entry0_sat_l(d,t,h) ∧ v ∈ t⟫
  obtainₛ E,se := ⟪d ∈ D | d ∉ C⟫
  rcases maximal_decides_d K pow ultra (fun d dc => ((sc d).mp dc).1) se with cu|eu
  · exact .inr (.inl ⟨C,cu,fun d dc => ((sc d).mp dc).2⟩)
  obtain ⟨G,gu,gb,ge⟩ := ultra.1.2.2.2 B E bu eu
  refine .inr (.inr ⟨G,gu,fun d dg => ?_⟩)
  obtain ⟨v,_,dv⟩ := gf.2.2 d ((sb d).mp (gb d dg)).1
  obtain ⟨t,_,dt⟩ := hf.2.2 d ((sb d).mp (gb d dg)).1
  rcases KP.ordinal_trichotomy_l K (og d v dv) (oh d t dt) with eq|vt|tv
  · exact (((sb d).mp (gb d dg)).2 ((sa d).mpr ⟨((sb d).mp (gb d dg)).1,v,dv,eq.symm ▸ dt⟩)).elim
  · exact (((se d).mp (ge d dg)).2 ((sc d).mpr ⟨((se d).mp (ge d dg)).1,v,t,dv,dt,vt⟩)).elim
  · exact ⟨t,v,dt,dv,tv⟩

include Z in
theorem class_rebase {D F V U X Q q g : M.Domain}
    (ultra : IsFilter_d (ℳ:=M) D U) (secs : RelSectionSet D F V X)
    (quo : RelQuotient U X Q) (qq : M.mem q Q) (gq : M.mem g q) :
    M.mem g X ∧ RelClass U X g q := by
  obtain ⟨h,hx,hq⟩ := (quo q).mp qq
  obtain ⟨gx,hg⟩ := (hq g).mp gq
  have hf := fn0_function_l K ((secs h).mp hx).1
  have gf := fn0_function_l K ((secs g).mp gx).1
  refine ⟨gx,fun k => (hq k).trans (and_congr_right fun _ => ?_)⟩
  exact ⟨fun hk => relEq_trans Z ultra hf.1 (relEq_symm hg) hk,
    fun gk => relEq_trans Z ultra gf.1 hg gk⟩

include Z in
theorem class_contains {D F V U X g q : M.Domain}
    (ultra : IsFilter_d (ℳ:=M) D U) (secs : RelSectionSet D F V X)
    (gx : M.mem g X) (gq : RelClass U X g q) : M.mem g q :=
  (gq g).mpr ⟨gx,relEq_refl Z ultra (fn0_function_l K ((secs g).mp gx).1)⟩

set_predicate RelClassLt / relClassLt_m (U q r) in M :=
  ⟪∃ g ∈ q,∃ h ∈ r,RelLt(U,g,h)⟫

include Z in
theorem classLt_read {D F V U X Q q r g h : M.Domain}
    (ultra : IsFilter_d (ℳ:=M) D U) (secs : RelSectionSet D F V X) (quo : RelQuotient U X Q)
    (qq : M.mem q Q) (rq : M.mem r Q) (gq : M.mem g q) (hr : M.mem h r) :
    RelClassLt U q r ↔ RelLt U g h := by
  constructor
  · rintro ⟨g',g'q,h',h'r,lt⟩
    obtain ⟨g'x,g'cl⟩ := class_rebase Z ultra secs quo qq g'q
    obtain ⟨h'x,h'cl⟩ := class_rebase Z ultra secs quo rq h'r
    have gf := fn0_function_l K ((secs g').mp g'x).1
    have hf := fn0_function_l K ((secs h').mp h'x).1
    exact relLt_right Z ultra hf.1 ((h'cl h).mp hr).2
      (relLt_left Z ultra gf.1 ((g'cl g).mp gq).2 lt)
  · exact fun lt => ⟨g,gq,h,hr,lt⟩

include Z in
theorem relative_ordinal_order {D F V U X Q : M.Domain}
    (ultra : Maximal_d (ℳ:=M) D U) (secs : RelSectionSet D F V X) (quo : RelQuotient U X Q)
    (ord : ∀ g,M.mem g X → ∀ d v,Rd_entry_d d v g → M.IsOrdinal v) :
    ∃ L,M.IsSetCodedLinearOrder J L Q ∧ ∀ q r,Rd_entry_d q r L ↔
      M.mem q Q ∧ M.mem r Q ∧ RelClassLt U q r := by
  obtainₛ L,rel,law := ⟪q,r ∈ Q | RelClassLt(U,q,r)⟫ using J
  refine ⟨L,⟨rel.1,⟨?_,?_⟩,?_⟩,law⟩
  · intro q qq edge
    obtain ⟨g,gx,gq⟩ := (quo q).mp qq
    have gq' := class_contains Z ultra.1 secs gx gq
    exact relLt_irrefl Z ultra (fn0_function_l K ((secs g).mp gx).1).1
      ((classLt_read Z ultra.1 secs quo qq qq gq' gq').mp ((law q q).mp edge).2.2)
  · intro q qq r rq s sq qr rs
    obtain ⟨g,gx,gq⟩ := (quo q).mp qq
    obtain ⟨h,hx,hr⟩ := (quo r).mp rq
    obtain ⟨k,kx,ks⟩ := (quo s).mp sq
    have gq' := class_contains Z ultra.1 secs gx gq
    have hr' := class_contains Z ultra.1 secs hx hr
    have ks' := class_contains Z ultra.1 secs kx ks
    have gh := (classLt_read Z ultra.1 secs quo qq rq gq' hr').mp ((law q r).mp qr).2.2
    have hk := (classLt_read Z ultra.1 secs quo rq sq hr' ks').mp ((law r s).mp rs).2.2
    exact (law q s).mpr ⟨qq,sq,(classLt_read Z ultra.1 secs quo qq sq gq' ks').mpr
      (relLt_trans Z ultra.1 (fn0_function_l K ((secs h).mp hx).1).1 (ord k kx) gh hk)⟩
  · intro q qq r rq
    obtain ⟨g,gx,gq⟩ := (quo q).mp qq
    obtain ⟨h,hx,hr⟩ := (quo r).mp rq
    rcases relLt_compare Z ultra (fn0_function_l K ((secs g).mp gx).1)
      (fn0_function_l K ((secs h).mp hx).1) (ord g gx) (ord h hx) with eq|lt|gt
    · have e : q=r := relative_class_mod_eq Z ultra.1 secs gx hx gq hr eq
      exact .inl (e ▸ fun _ => Iff.rfl)
    · exact .inr (.inl ((law q r).mpr ⟨qq,rq,g,class_contains Z ultra.1 secs gx gq,
        h,class_contains Z ultra.1 secs hx hr,lt⟩))
    · exact .inr (.inr ((law r q).mpr ⟨rq,qq,h,class_contains Z ultra.1 secs hx hr,
        g,class_contains Z ultra.1 secs gx gq,gt⟩))

#print axioms relative_ordinal_order
end UltimateL.HODSeat.RelativeDegree
