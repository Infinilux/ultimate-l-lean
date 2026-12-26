import UBStrongCodeQuotientRows
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2000000

theorem vp_bottom_section {D V X F B cf C Good z0 : M.Domain}
    (secs : RelSectionSet D F V X) (ff : M.IsSetFunctionFromTo J F D B)
    (range : M.IsUnionOf V B) (cfF : M.IsSetFunctionFromTo J cf D C)
    (zero : ∀ d a,Rd_entry_d d a F → M.mem z0 a)
    (actual : ∀ d a,M.mem d Good → Rd_entry_d d a F →
      ∃ a' b l z E T,VpLocalTuple cf d a' b l z E T ∧ M.mem z a) :
    ∃ s,M.mem s X ∧ ∀ d a b l z E T,M.mem d Good → VpLocalTuple cf d a b l z E T →
      Rd_entry_d d z s := by
  obtainₛ (point) s,sf,sr := ⟪d ∈ D ↦ i ∈ V | ∃ a,rd_entry0_sat_l(d,a,F) ∧ i ∈ a ∧
    ((d ∈ Good ∧ ∃ a' b l E T,VpLocalTuple(cf,d,a',b,l,i,E,T)) ∨ (d ∉ Good ∧ i=z0))⟫ using J
  case value =>
    intro d dd
    obtain ⟨a,aB,da⟩ := ff.2.2 d dd
    by_cases gd : M.mem d Good
    · obtain ⟨a',b,l,z,E,T,loc,za⟩ := actual d a gd da
      refine ⟨z,(range z).mpr ⟨a,aB,za⟩,⟨a,da,za,.inl ⟨gd,a',b,l,E,T,loc⟩⟩,?_⟩
      rintro j ⟨a'',da',ja',h⟩
      rcases h with ⟨_,a''',b',l',E',T',loc'⟩|⟨no,_⟩
      · exact (vp_tuple_at_unique Z cfF loc loc').2.2.2.1
      · exact (no gd).elim
    · have za := zero d a da
      exact ⟨z0,(range z0).mpr ⟨a,aB,za⟩,⟨a,da,za,.inr ⟨gd,rfl⟩⟩,
        fun j ⟨a',da',ja',h⟩=>h.elim (fun h=>(gd h.1).elim) (fun h=>h.2.symm)⟩
  have sx : M.mem s X := (secs s).mpr ⟨fn0_of_function_l K sf,fun d a i da di=>by
    obtain ⟨_,a',da',ia',_⟩ := (sr d i).mp di
    exact ff.1.2 d a' a da' da ▸ ia'⟩
  refine ⟨s,sx,fun d a b l z E T gd loc=>?_⟩
  obtain ⟨c,dc,tuple⟩ := loc
  have dd := cfF.input_mem_of_pairMember dc
  obtain ⟨i,_,di⟩ := sf.2.2 d dd
  obtain ⟨_,a',da,ia,h⟩ := (sr d i).mp di
  rcases h with ⟨_,a'',b',l',E',T',loc'⟩|⟨no,_⟩
  · exact (vp_tuple_at_unique Z cfF loc' ⟨c,dc,tuple⟩).2.2.2.1 ▸ di
  · exact (no gd).elim

/-- No arbitrary bottom representative is chosen: a genuine section
of local bottom labels is defined by replacement on the large set,
with a fixed default elsewhere. Its actual class is the unique
bottom of the quotient. -/
theorem vp_quotient_bottom {w D V X F B Q π U cf C Good z0 Kd S G G₀ t0 t1 t2 t3 t4 t5 k0 : M.Domain}
    (hw : M.IsOmega w) (tags : VpSixTags w t0 t1 t2 t3 t4 t5)
    (ultra : Maximal_d (ℳ:=M) D U) (secs : RelSectionSet D F V X) (quo : RelQuotient U X Q)
    (ff : M.IsSetFunctionFromTo J F D B) (range : M.IsUnionOf V B)
    (cfF : M.IsSetFunctionFromTo J cf D C) (zero : ∀ d a,Rd_entry_d d a F → M.mem z0 a)
    (πf : M.IsSetFunctionFromTo J π X Q)
    (classLaw : ∀ f q,Rd_entry_d f q π ↔ M.mem f X ∧ RelClass U X f q)
    (Gf : M.IsSetFunctionFromTo J G S G₀) (cp : M.IsCartesianProduct J S w Kd)
    (rows : ∀ key R t k,Rd_entry_d key R G → KPair_d M key t k →
      VpCodeRow cf D V t k t0 t1 t2 t3 t4 t5 R)
    (k0d : M.mem k0 Kd) (large : M.mem Good U)
    (actual : ∀ d a,M.mem d Good → Rd_entry_d d a F →
      ∃ a' b l z E T,VpLocalTuple cf d a' b l z E T ∧ M.mem z a) :
    ∃ zq,M.mem zq Q ∧ ∀ q,M.mem q Q → (VpQAtom U G t2 k0 q q ↔ q=zq) := by
  obtain ⟨s,sx,sr⟩ := vp_bottom_section Z secs ff range cfF zero actual
  obtain ⟨zq,zqQ,szq⟩ := πf.2.2 s sx
  have sc := class_contains Z ultra.1 secs sx ((classLaw s zq).mp szq).2
  obtain ⟨key,pair⟩ := J.total t2 k0
  obtain ⟨R,_,kr⟩ := Gf.2.2 key ((cp key).mpr ⟨t2,tags.w2,k0,k0d,pair⟩)
  have row := rows key R t2 k0 kr pair
  have ss := fn0_function_l K ((secs s).mp sx).1
  have slift : VpLift U R s s := by
    refine ⟨Good,large,fun d gd=>?_⟩
    have dd := ultra.1.1 Good large d gd
    obtain ⟨a,_,da⟩ := ff.2.2 d dd
    obtain ⟨a',b,l,z,E,T,loc,za⟩ := actual d a gd da
    have dz := sr d a' b l z E T gd loc
    have zv := ss.output_mem_of_pairMember dz
    have atom := (vp_code_atoms_read Z hw tags cfF (i:=z) (j:=z) (k:=k0) loc).2.2.1
    exact ⟨z,z,dz,dz,(vp_code_row_read Z row).mpr ⟨dd,zv,zv,atom.mpr ⟨rfl,rfl⟩⟩⟩
  refine ⟨zq,zqQ,fun q qq=>?_⟩
  constructor
  · intro h
    obtain ⟨f,fx,fc⟩ := (quo q).mp qq
    have fq := class_contains Z ultra.1 secs fx fc
    have ff' := fn0_function_l K ((secs f).mp fx).1
    obtain ⟨A,au,hit⟩ := (vp_class_lift_read Z ultra.1 secs quo qq qq fq fq).mp
      ((vp_qatom_read Z Gf pair kr).mp h)
    obtain ⟨D',du,da,dg⟩ := ultra.1.2.2.2 A Good au large
    have eq : RelEq U f s := by
      refine ⟨D',du,fun d dd'=>?_⟩
      have gd := dg d dd'
      have dd := ultra.1.1 D' du d dd'
      obtain ⟨a,_,dfa⟩ := ff.2.2 d dd
      obtain ⟨a',b,l,z,E,T,loc,za⟩ := actual d a gd dfa
      have dz := sr d a' b l z E T gd loc
      obtain ⟨i,j,di,dj,rel⟩ := hit d (da d dd')
      have atom := (vp_code_atoms_read Z hw tags cfF (i:=i) (j:=j) (k:=k0) loc).2.2.1
      have iz := (atom.mp ((vp_code_row_read Z row).mp rel).2.2.2).2
      exact ⟨i,di,iz.symm ▸ dz⟩
    exact relative_class_mod_eq Z ultra.1 secs fx sx fc ((classLaw s zq).mp szq).2 eq
  · intro eq
    subst q
    exact (vp_qatom_read Z Gf pair kr).mpr ⟨s,sc,s,sc,slift⟩

#print axioms vp_bottom_section
#print axioms vp_quotient_bottom
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
