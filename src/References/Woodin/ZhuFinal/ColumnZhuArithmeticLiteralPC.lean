import ColumnZhuArithmeticPC
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.RouteUniform
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 6000000

/-- The complete actual direct diagram test uses only the three literal
input reals b,r,d and fixed finite parameters. It is SCS. -/
theorem zhu_arithmetic_literal_pc {w R θ z f g one:M.Domain}
    (real:Baire_d J w R)(ad:AD_d J)(dc:Dc_d J w)(th:Theta J R θ)
    (ze:∀t,¬M.mem t z)(zw:M.mem z w)(idx:Kc_index_d J w f g)(ow:M.mem one w):
    VpNameTest Z w R θ (fun a:Fin 3→M.Domain=>ZhuArithmeticAt w z f g one (a 0) (a 1) (a 2)):=by
  obtain ⟨wh,re⟩:=gh_counted_omega_reals Z real.1
  have zh:=gh_hc_trans w wh z zw
  have oh:=gh_hc_trans w wh one ow
  obtain ⟨nw,nwr,nwn⟩:=zhu_realized_hc_name Z real zw idx wh
  obtain ⟨nz,nzr,nzn⟩:=zhu_realized_hc_name Z real zw idx zh
  obtain ⟨nf,nfr,nfn⟩:=zhu_realized_hc_name Z real zw idx (re f idx.fst)
  obtain ⟨ng,ngr,ngn⟩:=zhu_realized_hc_name Z real zw idx (re g idx.snd)
  obtain ⟨no,nor,non⟩:=zhu_realized_hc_name Z real zw idx oh
  let core (v:Fin 11→M.Domain):Prop:=
    (∃a:Fin 8→M.Domain,(∀i,Kh_name_d w z f g (v (Fin.castAdd 3 i)) (a i))∧
      Kh_truth_d z (Kh_counted_d w) zhuArithmeticHC a)∧
      Kh_name_d w z f g (v 5) (v 8)∧Kh_name_d w z f g (v 6) (v 9)∧Kh_name_d w z f g (v 7) (v 10)
  have h0:VpNameTest Z w R θ (fun v:Fin 11→M.Domain=>∃a:Fin 8→M.Domain,
      (∀i,Kh_name_d w z f g (v (Fin.castAdd 3 i)) (a i))∧Kh_truth_d z (Kh_counted_d w) zhuArithmeticHC a):=
    vp_name_rename Z (Fin.castAdd 3) (zhu_pure_named_pc Z real ad dc th ze zw idx zhuArithmeticHC)
  have hn:=zhu_real_named_pc Z real ad dc th ze zw idx
  have hb:VpNameTest Z w R θ (fun v:Fin 11→M.Domain=>Kh_name_d w z f g (v 5) (v 8)):=
    vp_name_rename Z (fun i:Fin 2=>[5,8].get i) hn
  have hr:VpNameTest Z w R θ (fun v:Fin 11→M.Domain=>Kh_name_d w z f g (v 6) (v 9)):=
    vp_name_rename Z (fun i:Fin 2=>[6,9].get i) hn
  have hd:VpNameTest Z w R θ (fun v:Fin 11→M.Domain=>Kh_name_d w z f g (v 7) (v 10)):=
    vp_name_rename Z (fun i:Fin 2=>[7,10].get i) hn
  have pc:VpNameTest Z w R θ core:=vp_name_and Z real ad dc th h0
    (vp_name_and Z real ad dc th hb (vp_name_and Z real ad dc th hr hd))
  have p0:=vp_name_pin Z real ad dc th nw nwr pc
  have p1:=vp_name_pin Z real ad dc th nz nzr p0
  have p2:=vp_name_pin Z real ad dc th nf nfr p1
  have p3:=vp_name_pin Z real ad dc th ng ngr p2
  have p4:=vp_name_pin Z real ad dc th no nor p3
  have eb:=vp_name_ex Z real ad dc th p4
  have er:=vp_name_ex Z real ad dc th eb
  have ed:=vp_name_ex Z real ad dc th er
  refine vp_name_congr Z real ed ?_
  intro v vr
  let a:Fin 8→M.Domain:=fun i=>[w,z,f,g,one,v 0,v 1,v 2].get i
  have ah:∀i,Kh_counted_d w (a i):=Fin.cases wh (Fin.cases zh (Fin.cases (re f idx.fst)
    (Fin.cases (re g idx.snd) (Fin.cases oh (Fin.cases (re _ (fn0_of_function_l K ((real.2 _).mp (vr 0))))
      (Fin.cases (re _ (fn0_of_function_l K ((real.2 _).mp (vr 1))))
        (Fin.cases (re _ (fn0_of_function_l K ((real.2 _).mp (vr 2)))) (fun i=>i.elim0))))))))
  refine Iff.trans ?_ (zhu_arithmetic_HC_read Z real.1 zh ah)
  change (∃d,M.mem d R∧∃r,M.mem r R∧∃b,M.mem b R∧core
    (Fin.cases nw (Fin.cases nz (Fin.cases nf (Fin.cases ng (Fin.cases no
      (Fin.cases b (Fin.cases r (Fin.cases d v)))))))))↔_
  constructor
  · rintro ⟨d,dr,r,rr,b,br,⟨a',names,h⟩,bn,rn,dn⟩
    have uniq {u c c':M.Domain}(un:Kh_name_d w z f g u c)(vn:Kh_name_d w z f g u c'):c=c':=
      zhu_literal_hc_name_unique Z real ze zw idx un vn
    have eq:a'=a:=funext (Fin.cases (uniq (names 0) nwn) (Fin.cases (uniq (names 1) nzn)
      (Fin.cases (uniq (names 2) nfn) (Fin.cases (uniq (names 3) ngn) (Fin.cases (uniq (names 4) non)
        (Fin.cases (uniq (names 5) bn) (Fin.cases (uniq (names 6) rn)
          (Fin.cases (uniq (names 7) dn) (fun i=>i.elim0)))))))))
    rw [eq] at h; exact h
  · intro h
    obtain ⟨b,br,bn⟩:=zhu_realized_hc_name Z real zw idx (ah 5)
    obtain ⟨r,rr,rn⟩:=zhu_realized_hc_name Z real zw idx (ah 6)
    obtain ⟨d,dr,dn⟩:=zhu_realized_hc_name Z real zw idx (ah 7)
    exact ⟨d,dr,r,rr,b,br,⟨a,Fin.cases nwn (Fin.cases nzn (Fin.cases nfn (Fin.cases ngn
      (Fin.cases non (Fin.cases bn (Fin.cases rn (Fin.cases dn (fun i=>i.elim0)))))))),h⟩,bn,rn,dn⟩

#print axioms zhu_arithmetic_literal_pc
end UltimateL.RouteCol
