import ColumnVpRankKPi
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_predicate VpDigitLookup / vpDigitLookup_m (w Q J c i j m) in M :=
  ⟪∃p∈Q,∃n∈w,kpair0_sat_l(p,i,j)∧rd_entry0_sat_l(p,n,J)∧rd_entry0_sat_l(n,m,c)⟫
set_predicate VpSequenceRead / vpSequenceRead_m (w Q J c i y) in M :=
  ⟪∀j∈w,∀m∈w,rd_entry0_sat_l(j,m,y)↔VpDigitLookup(w,Q,J,c,i,j,m)⟫

theorem vp_real_sequence_code {w R Q J F : M.Domain}
    (real : Baire_d I w R) (prod : M.IsCartesianProduct I Q w w)
    (inj : M.IsSetInjectionFromTo I J Q w)
    (ff : M.IsSetFunctionFromTo I F w R) :
    ∃c,M.mem c R∧∀i y,M.mem i w→M.mem y R→
      (Rd_entry_d i y F↔VpSequenceRead (M:=M) w Q J c i y) := by
  obtainₛ (point) H,hf,hr := ⟪p∈Q ↦ m∈w |
    ∃i∈w,∃j∈w,∃y∈R,kpair0_sat_l(p,i,j)∧rd_entry0_sat_l(i,y,F)∧rd_entry0_sat_l(j,m,y)⟫ using I
  case value =>
    intro p pq
    obtain ⟨i,iw,j,jw,pij⟩ := (prod p).mp pq
    obtain ⟨y,yr,iy⟩ := ff.2.2 i iw
    obtain ⟨m,mw,jm⟩ := ((real.2 y).mp yr).2.2 j jw
    refine ⟨m,mw,⟨i,iw,j,jw,y,yr,pij,iy,jm⟩,?_⟩
    rintro m' ⟨i',i'w,j',j'w,y',y'r,pij',iy',jm'⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pij pij'
    obtain rfl := ff.1.2 i y y' iy iy'
    exact ((real.2 y).mp yr).1.2 j m m' jm jm'
  obtain ⟨z,ze,zw⟩ := real.1.1.1
  obtain ⟨c,cf,cr⟩ := nv_encode_l I Z inj hf zw
  have digit i j m (iw : M.mem i w) (jw : M.mem j w) :
      VpDigitLookup (M:=M) w Q J c i j m ↔ ∃y,M.mem y R∧Rd_entry_d i y F∧Rd_entry_d j m y := by
    constructor
    · rintro ⟨p,pq,n,nw,pij,pn,nm⟩
      have nm' := (cr p m pq).mp ⟨n,pn,nm⟩
      obtain ⟨_,i',i'w,j',j'w,y,yr,pij',iy,jm⟩ := (hr p m).mp nm'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pij pij'
      exact ⟨y,yr,iy,jm⟩
    · rintro ⟨y,yr,iy,jm⟩
      obtain ⟨p,pij⟩ := I.total i j
      have pq := (prod p).mpr ⟨i,iw,j,jw,pij⟩
      obtain ⟨n,pn,nm⟩ := (cr p m pq).mpr ((hr p m).mpr ⟨pq,i,iw,j,jw,y,yr,pij,iy,jm⟩)
      exact ⟨p,pq,n,inj.1.output_mem_of_pairMember pn,pij,pn,nm⟩
  refine ⟨c,(real.2 c).mpr cf,?_⟩
  intro i y iw yr
  constructor
  · intro iy j jw m mw
    exact ⟨fun jm=>(digit i j m iw jw).mpr ⟨y,yr,iy,jm⟩,fun d=>by
      obtain ⟨y',y'r,iy',jm⟩ := (digit i j m iw jw).mp d
      exact ff.1.2 i y' y iy' iy ▸ jm⟩
  · intro r
    obtain ⟨y',y'r,iy'⟩ := ff.2.2 i iw
    have yf := (real.2 y).mp yr
    have yf' := (real.2 y').mp y'r
    have eq : y=y' := yf.1.1.eq_of_pairMember_iff Z.1 yf'.1.1 fun j m=>by
      constructor
      · intro jm
        have jm' := (digit i j m iw (yf.input_mem_of_pairMember jm)).mp
          ((r j (yf.input_mem_of_pairMember jm) m (yf.output_mem_of_pairMember jm)).mp jm)
        obtain ⟨y'',_,iy'',hit⟩ := jm'
        exact ff.1.2 i y'' y' iy'' iy' ▸ hit
      · intro jm
        have jw := yf'.input_mem_of_pairMember jm
        have mw := yf'.output_mem_of_pairMember jm
        exact (r j jw m mw).mpr ((digit i j m iw jw).mpr ⟨y',y'r,iy',jm⟩)
    exact eq.symm ▸ iy'

theorem vp_digit_lookup_delta {n} (w Q J c i j m : Term n) :
    (vpDigitLookup_m w Q J c i j m).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))
theorem vp_sequence_read_delta {n} (w Q J c i y : Term n) :
    (vpSequenceRead_m w Q J c i y).IsDelta0 :=
  .forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (vp_digit_lookup_delta ..)))

/-- Every actual countable sequence of local reals is in a transitive
rud enclosure that contains all local reals and the true arithmetic
numbering. Thus ACω(R) can descend without importing full AC. -/
theorem vp_real_sequence_rud_capture {w R Q J F D U : M.Domain}
    (real : Baire_d I w R) (prod : M.IsCartesianProduct I Q w w)
    (inj : M.IsSetInjectionFromTo I J Q w) (ff : M.IsSetFunctionFromTo I F w R)
    (tr : M.TransitiveSet D) (cl : Rd_closed_d D)
    (ud : M.mem U D) (ut : M.TransitiveSet U)
    (wu : M.mem w U) (ru : M.mem R U) (qu : M.mem Q U) (ju : M.mem J U) :
    M.mem F D := by
  obtain ⟨c,cr,read⟩ := vp_real_sequence_code Z real prod inj ff
  have cu := ut R ru c cr
  obtain ⟨A,ad,ar⟩ := cl.exists_l K .prod (tr U ud w wu) (tr U ud R ru) (tr U ud w wu)
  have ae := rd_fun_enclosed_l K cl ⟨U,ud,ut,wu⟩ ⟨U,ud,ut,ru⟩ ⟨U,ud,ut,wu⟩ ar
  obtain ⟨V,vd,vt,uv,cov⟩ := rd_finite_enclosed_l K cl ud ut [A] (fun p h=>by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    exact h ▸ ae)
  let ρ : Env M 5 := ⟨fun i=>[w,R,Q,J,c].get i,fun _=>w⟩
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest) (vpSequenceRead_m (.bound 3) (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest)))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (vp_sequence_read_delta ..))) }
  have sat p : φ.toUnarySchema.denote ρ p↔∃i,M.mem i w∧∃y,M.mem y R∧
      KPair_d M p i y∧VpSequenceRead (M:=M) w Q J c i y := by
    simp only [φ,ρ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,kpair0_sat_l Z.1,vpSequenceRead_sat_l Z.1]
    rfl
  have ρv (i : Fin 5) : M.mem (ρ.bound i) V := Fin.cases (motive:=fun j=>M.mem (ρ.bound j) V) (uv _ wu)
    (Fin.cases (uv _ ru) (Fin.cases (uv _ qu) (Fin.cases (uv _ ju) (Fin.cases (uv _ cu) (fun j=>j.elim0))))) i
  obtain ⟨G,gd,gr⟩ := rd_separation_l K cl tr vd vt φ ρ ρv (cov A (by simp))
  have eq : G=F := Z.1.eq_of_same_members _ _ fun p=>by
    constructor
    · intro pg
      obtain ⟨i,iw,y,yr,piy,rd⟩ := (sat p).mp ((gr p).mp pg).2
      obtain ⟨q,qiy,qf⟩ := (read i y iw yr).mpr rd
      exact kpair_unique_l M Z.1 qiy piy ▸ qf
    · intro pf
      obtain ⟨i,y,piy⟩ := ff.1.1 p pf
      have iy : Rd_entry_d i y F := ⟨p,piy,pf⟩
      have iw := ff.input_mem_of_pairMember iy
      have yr := ff.output_mem_of_pairMember iy
      exact (gr p).mpr ⟨(ar p).mpr ⟨i,y,iw,yr,piy⟩,(sat p).mpr ⟨i,iw,y,yr,piy,(read i y iw yr).mp iy⟩⟩
  exact eq ▸ gd

#print axioms vp_real_sequence_rud_capture
end UltimateL.RouteCol

